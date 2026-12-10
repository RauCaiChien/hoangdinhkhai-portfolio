#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
OPS AUTOMATION STUDIO — Bản mô phỏng tương tác cho Portfolio (100% Offline)
==========================================================================
Hợp nhất logic của 3 công cụ vận hành thành một môi trường chạy THẬT trên
Local Mock Dashboard tích hợp sẵn (không cần dashboard công ty, không cookie,
không token, không dữ liệu thật, không cần pip install).

Ba mô-đun tương tác trực tiếp:
  1) TÌM GIÁO VIÊN CỐ ĐỊNH (Web + CLI)
     - Quét lịch đa luồng qua HTTP tới Mock Dashboard nội bộ.
     - Kiểm tra đủ N ô 30 phút liên tiếp (1/2/3 ô), quá khứ (bằng chứng đã dạy)
       và tương lai (mở lịch / approved / đỏ Show / cảnh báo Hide).
     - Tự tra hồ sơ học viên cho các ca Hide (Hệ thống gán vs Ops cài).
     - Thuật toán ghép tối đa 3 GV (Greedy Set-Cover) + xuất CSV.
     - Bộ điều tốc thích ứng (Adaptive Rate Limiter): tự tăng/giảm tốc & tạm dừng
       khi gặp HTTP 429.

  2) RADAR SĂN CA BÙ RATE (History-First Radar + JSON Radar song song)
     - Gom booking cần GV theo khung giờ & thời lượng, nạp sẵn form/CSRF nóng.
     - Quét song song History Radar (danh sách ca Cancelled) và JSON Radar.
     - Quy tắc Sạch Lịch Sử (Revenue vs Income):
         * Revenue > 0              -> Học viên hủy (100% / 50% comp) -> BẮT NGAY
         * Income > 0, Revenue = 0  -> Ops hủy (dù chữ ghi HV hủy)     -> CHẶN TUYỆT ĐỐI
         * 0% comp / GV / Hệ thống  -> Không bù rate                   -> CHẶN
     - Bắn POST gán thẳng, giám sát ổn định sau gán, tự phát hiện Ops gỡ GV để
       cấm tạm GV và đưa booking quay lại hàng chờ.
     - Bảng điều khiển kích hoạt kịch bản (HV hủy, Ops hủy, đua tốc độ, Ops gỡ...)
       giúp dễ dàng quay video demo portfolio.

  3) MOCK DASHBOARD & GIÁM SÁT ĐIỀU TỐC
     - Biểu đồ real-time tốc độ request (req/s), độ trễ (ms) và sự kiện HTTP 429.
     - Nút giả lập quá tải server (429) trực tiếp khi đang quét để minh họa cơ chế
       tự giảm tốc & hồi phục.
     - Trình xem dữ liệu giả lập (Giáo viên, Lịch, Booking) của Mock Dashboard.

  4) COMPANY DASHBOARD TƯƠNG TÁC + SPLIT-SCREEN 50/50 + LIVE API TRACE
     - Cổng LMS giả lập riêng biệt (/company-dashboard): Lịch tuần GV sửa trực tiếp
       từng ô 30 phút, bàn Ops quản lý Booking/Hủy ca/Gỡ GV, và bảng Hồ sơ Ưu tiên HV.
     - Chế độ Chia đôi màn hình (/ và /split): Trái là Dashboard công ty, Phải là Tool
       tự động hóa, Đáy là Live API Trace hiển thị mọi HTTP request/JSON thật đi qua /mock/.
     - Sẵn sàng deploy Cloud (Render / Koyeb / HF Spaces) qua biến môi trường PORT/HOST.

Cách chạy:
    python ops_portfolio_demo_v2.py              # mở Split-Screen tại http://127.0.0.1:8080
    python ops_portfolio_demo_v2.py --port 8000  # đổi cổng
    python ops_portfolio_demo_v2.py --cli        # chạy bản mô phỏng trong terminal
    python ops_portfolio_demo_v2.py --no-browser # chạy chế độ server / cloud (Render)

Yêu cầu: Python 3.8+ (chỉ dùng thư viện chuẩn).
"""

import argparse
import csv
import io
import json
import os
import random
import re
import sys
import threading
import time
import unicodedata
import uuid
import webbrowser
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import date, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qs, urlencode, urlparse
from urllib.request import Request, urlopen

# =====================================================================================
#  HẰNG SỐ & CHƯƠNG TRÌNH HỌC GIẢ LẬP
# =====================================================================================
WD_LABEL = ["T2", "T3", "T4", "T5", "T6", "T7", "CN"]
STEP = timedelta(minutes=30)

PROGRAMS = [
    {"id": "101", "name": "English Primary 45M", "shifts": 2, "mins": 45},
    {"id": "102", "name": "English Junior 45M", "shifts": 2, "mins": 45},
    {"id": "103", "name": "English Speaking 45M", "shifts": 2, "mins": 45},
    {"id": "104", "name": "IELTS Foundation 60M", "shifts": 2, "mins": 60},
    {"id": "105", "name": "Business English 60M", "shifts": 2, "mins": 60},
    {"id": "106", "name": "English Kids Fast 25M (1 ca)", "shifts": 1, "mins": 25},
    {"id": "107", "name": "Math Thinking I 45M", "shifts": 2, "mins": 45},
    {"id": "108", "name": "Math Test 25M (1 ca)", "shifts": 1, "mins": 25},
    {"id": "109", "name": "Chinese HSK Basic 60M", "shifts": 2, "mins": 60},
    {"id": "110", "name": "Corporate Intensive 90M (3 ca)", "shifts": 3, "mins": 90},
]
PROG_BY_ID = {p["id"]: p for p in PROGRAMS}
PROG_BY_NAME = {p["name"].lower(): p["id"] for p in PROGRAMS}

VN_HO = [
    "Nguyễn", "Trần", "Lê", "Phạm", "Hoàng", "Huỳnh", "Phan", "Vũ", "Võ",
    "Đặng", "Bùi", "Đỗ", "Hồ", "Ngô", "Dương", "Lý", "Đinh", "Đoàn", "Lâm", "Trịnh",
]
VN_DEM = ["Minh", "Ngọc", "Thu", "Quốc", "Anh", "Gia", "Thanh", "Phương", "Khánh", "Hoài", "Bảo", "Hải"]
VN_TEN = [
    "An", "Bình", "Chi", "Dung", "Giang", "Hà", "Hạnh", "Huy", "Khoa", "Lan",
    "Linh", "Mai", "Nam", "Nhung", "Oanh", "Phúc", "Quyên", "Sơn", "Tâm", "Thảo",
    "Thư", "Trang", "Trung", "Tú", "Vân", "Vy", "Yến", "Hương", "Kiên", "Lộc",
]
PH_FIRST = ["Maria", "Anna", "Grace", "Camille", "Clarisse", "Rhea", "Mark", "Carlo", "Paolo", "Jerome", "Bianca", "Tricia"]
PH_LAST = ["Santos", "Reyes", "Cruz", "Garcia", "Mendoza", "Torres", "Ramos", "Flores", "Villanueva", "Bautista"]
ID_FIRST = ["Siti", "Dewi", "Putri", "Rina", "Ayu", "Budi", "Agus", "Rizky", "Dian", "Nadia"]
ID_LAST = ["Wijaya", "Santoso", "Pratama", "Kusuma", "Saputra", "Lestari", "Hidayat", "Utami"]
OPS_STAFF = ["Ops. Minh Anh", "Ops. Hoàng Nam", "Ops. Thùy Linh", "Ops. Quốc Bảo"]

VN_SURNAMES_UPPER = [
    "NGUYỄN", "TRẦN", "LÊ", "PHẠM", "HUỲNH", "HOÀNG", "PHAN", "VŨ", "VÕ",
    "ĐẶNG", "BÙI", "ĐỖ", "HỒ", "NGÔ", "DƯƠNG", "LÝ", "ĐINH", "ĐOÀN", "LÂM", "TRỊNH",
]
SURNAME_RE = re.compile(r"\b(?:" + "|".join(VN_SURNAMES_UPPER) + r")\b")
TARGET_KEYWORDS = ["BÙ RATE", "BU RATE", "COMPENSATE", "SUB TEACHER"]
BANNED_KEYWORDS = ["PHIL", "NATIVE", "INDONESIA", "GLOBAL", "FOREIGN", "THAI"]


def week_monday(d):
    return d - timedelta(days=d.weekday())


def slot_label(slot):
    return "%s %02d:%02d" % (WD_LABEL[slot[0]], slot[1], slot[2])


def norm_upper(s):
    return unicodedata.normalize("NFC", s or "").upper()


def norm_cancel(s):
    t = norm_upper(s)
    t = t.replace("HUỶ", "HỦY").replace("HOÀ", "HÒA").replace("HOÁ", "HÓA")
    return " ".join(t.split())


def id_set(text):
    return {int(x) for x in re.findall(r"\d+", text or "")}


# =====================================================================================
#  THẾ GIỚI DỮ LIỆU GIẢ LẬP (MOCK DASHBOARD BACKEND)
# =====================================================================================
class MockDashboard:
    """Mô phỏng hệ thống Dashboard EdTech chạy hoàn toàn trong RAM."""

    def __init__(self, seed=42):
        self.lock = threading.RLock()
        self.seed = seed
        self.latency_ms = (15, 45)
        self.force_429_until = 0.0
        self.auto_429_threshold = 0  # 0 = tắt tự chặn theo ngưỡng, chỉ chặn khi bật giả lập hoặc > ngưỡng
        self.metrics_lock = threading.Lock()
        self.req_buckets = {}        # int(epoch_sec) -> {"ok": 0, "429": 0, "ms_sum": 0.0, "n": 0}
        self.server_events = deque(maxlen=40)
        self.api_trace = deque(maxlen=60)
        self.trace_seq = 0
        self.reset(seed)

    def reset(self, seed=None):
        with self.lock:
            if seed is not None:
                self.seed = int(seed)
            rng = random.Random(self.seed)
            self.rng = rng
            self.force_429_until = 0.0
            self.teachers = {}
            self.teacher_schedules = {}    # tid -> {datetime_cell: state}
            self.teacher_bookings = {}     # tid -> {datetime_cell: [booking_dict]}
            self.student_priorities = {}   # (student_id, program_id) -> [row_dict]
            self.radar_bookings = {}       # bid -> booking dict for Tool 2 (Radar)
            self.cancelled_feed = []       # list of cancelled session dicts (newest first)
            self.slot_sub_pool = {}        # (start_str, end_str, mins) -> list of available sub teachers
            self.cancel_seq = 88000
            self.booking_seq = 91000
            self._build_teachers(rng)
            self._build_radar_world(rng)
            self.record_server_event("info", f"Đã khởi tạo dữ liệu giả lập (seed={self.seed}): {len(self.teachers)} GV, {len(self.radar_bookings)} booking chờ GV.")

    def record_server_event(self, level, text):
        with self.metrics_lock:
            self.server_events.appendleft({
                "time": datetime.now().strftime("%H:%M:%S"),
                "level": level,
                "text": text,
            })

    def record_http(self, status_code, ms):
        sec = int(time.time())
        with self.metrics_lock:
            b = self.req_buckets.setdefault(sec, {"ok": 0, "429": 0, "ms_sum": 0.0, "n": 0})
            b["n"] += 1
            b["ms_sum"] += ms
            if status_code == 429:
                b["429"] += 1
            else:
                b["ok"] += 1
            # Giữ 120 giây gần nhất
            cutoff = sec - 120
            for k in list(self.req_buckets.keys()):
                if k < cutoff:
                    del self.req_buckets[k]

    def get_metrics(self):
        now = int(time.time())
        series = []
        with self.metrics_lock:
            for s in range(now - 59, now + 1):
                b = self.req_buckets.get(s, {"ok": 0, "429": 0, "ms_sum": 0.0, "n": 0})
                avg_ms = round(b["ms_sum"] / b["n"], 1) if b["n"] else 0.0
                series.append({"t": s, "label": datetime.fromtimestamp(s).strftime("%H:%M:%S"),
                               "ok": b["ok"], "r429": b["429"], "total": b["n"], "avg_ms": avg_ms})
            ev = list(self.server_events)
        rem_429 = max(0, int(self.force_429_until - time.time()))
        return {
            "series": series,
            "events": ev,
            "force_429_rem": rem_429,
            "auto_429_threshold": self.auto_429_threshold,
            "seed": self.seed,
            "teacher_count": len(self.teachers),
            "radar_booking_count": len(self.radar_bookings),
            "cancel_feed_count": len(self.cancelled_feed),
        }

    def trigger_overload(self, seconds=8):
        self.force_429_until = time.time() + max(2, int(seconds))
        self.record_server_event("warn", f"Kích hoạt giả lập Server quá tải (HTTP 429) trong {seconds} giây.")

    def should_429(self):
        now = time.time()
        if now < self.force_429_until:
            return True
        if self.auto_429_threshold > 0:
            sec = int(now)
            with self.metrics_lock:
                b = self.req_buckets.get(sec)
                if b and b["n"] >= self.auto_429_threshold:
                    return True
        return False

    def _build_teachers(self, rng):
        today = date.today()
        base_mon = week_monday(today) - timedelta(days=21)  # 3 tuần quá khứ -> 4 tuần tương lai
        used_names = set()
        stu_seq = 50000
        bk_seq = 70000

        for idx in range(72):
            tid = 1001 + idx
            r_nat = rng.random()
            if r_nat < 0.62:
                nat = "Vietnamese"
                region = rng.choice(["Miền Bắc", "Miền Trung", "Miền Nam"])
                gender = rng.choice(["Nữ", "Nữ", "Nam"])
                while True:
                    name = f"{rng.choice(VN_HO)} {rng.choice(VN_DEM)} {rng.choice(VN_TEN)}"
                    if name not in used_names:
                        used_names.add(name)
                        break
            elif r_nat < 0.86:
                nat = "Philippines"
                region = ""
                gender = rng.choice(["Nữ", "Nữ", "Nam"])
                while True:
                    name = f"{rng.choice(PH_FIRST)} {rng.choice(PH_LAST)}"
                    if name not in used_names:
                        used_names.add(name)
                        break
            else:
                nat = "Indonesia"
                region = ""
                gender = rng.choice(["Nữ", "Nam"])
                while True:
                    name = f"{rng.choice(ID_FIRST)} {rng.choice(ID_LAST)}"
                    if name not in used_names:
                        used_names.add(name)
                        break

            # Chương trình GV được phép dạy
            progs = set()
            for p in PROGRAMS:
                if p["id"] == "109" and nat != "Vietnamese":
                    continue
                if rng.random() < 0.72:
                    progs.add(p["id"])
            progs.update({"101", "102", "103", "104"})  # đảm bảo chương trình phổ biến luôn có đông GV

            score = rng.randint(68, 99)
            self.teachers[tid] = {
                "id": tid,
                "name": name,
                "gender": gender,
                "nationality": nat,
                "group": "Local" if nat == "Vietnamese" else "SEA",
                "region": region,
                "score": score,
                "programs": sorted(progs),
            }

            # Sinh lịch thực tế theo từng khối giờ cố định lặp qua 7 tuần
            sched = {}
            bks = {}
            # Mỗi ngày trong tuần, GV mở 1-2 khối giờ quen thuộc (đặc biệt khung 18:00-21:30)
            weekly_pattern = {}
            for wd in range(7):
                day_slots = set()
                if rng.random() < 0.82:
                    # Khối tối phổ biến
                    h0 = rng.choice([17, 18, 18, 19, 19, 20])
                    length = rng.choice([4, 5, 6, 7, 8])
                    for k in range(length):
                        m = h0 * 60 + k * 30
                        if m < 22 * 60:
                            day_slots.add(m)
                if rng.random() < 0.35:
                    # Khối sáng/chiều
                    h0 = rng.choice([8, 9, 14, 15])
                    for k in range(rng.choice([3, 4, 5])):
                        m = h0 * 60 + k * 30
                        if m < 17 * 60:
                            day_slots.add(m)
                weekly_pattern[wd] = sorted(day_slots)

            # Gán một số khung cố định (Show hoặc Hide) hoặc dạy HV thường cho GV
            fixed_slots = {}   # (wd, mins) -> {"mode": "show"|"hide", "src": "system"|"ops", ...}
            regular_slots = set()
            for wd, mins_list in weekly_pattern.items():
                # xét các mốc chẵn 60p để đặt booking 2 ô
                for m in mins_list:
                    if m % 60 == 0 and (m + 30) in mins_list:
                        roll = rng.random()
                        if roll < 0.14:
                            stu_seq += 1
                            mode = "show" if rng.random() < 0.62 else "hide"
                            src = "system" if rng.random() < 0.58 else "ops"
                            pid = rng.choice(["101", "102", "103", "104"])
                            fixed_slots[(wd, m)] = {
                                "mode": mode, "src": src, "ops": rng.choice(OPS_STAFF),
                                "uid": str(stu_seq), "code": f"HV{stu_seq}",
                                "pid": pid, "prog": PROG_BY_ID[pid]["name"],
                            }
                            if mode == "hide":
                                self.student_priorities.setdefault((str(stu_seq), pid), []).append({
                                    "days": [WD_LABEL[wd]],
                                    "time": f"{m // 60:02d}:{m % 60:02d}",
                                    "name": name,
                                    "kind": src,
                                    "ops": "Hệ thống" if src == "system" else fixed_slots[(wd, m)]["ops"],
                                    "show": False,
                                })
                        elif roll < 0.56:
                            regular_slots.add((wd, m))

            now = datetime.now()
            for w in range(7):
                mon = base_mon + timedelta(days=7 * w)
                for wd in range(7):
                    d = mon + timedelta(days=wd)
                    for m in weekly_pattern[wd]:
                        dt = datetime(d.year, d.month, d.day, m // 60, m % 60)
                        # Thỉnh thoảng GV đóng lịch 1 buổi ngẫu nhiên ở 1 tuần nào đó
                        if rng.random() < 0.06:
                            sched[dt] = "none"
                            continue
                        sched[dt] = "gray"

                    # Đặt booking vào các khung cố định & khung HV thường
                    for m in weekly_pattern[wd]:
                        dt = datetime(d.year, d.month, d.day, m // 60, m % 60)
                        if (wd, m) in fixed_slots:
                            fs = fixed_slots[(wd, m)]
                            bk_seq += 1
                            is_past = dt < now
                            sid = 5 if is_past else 4
                            st_txt = "completed" if is_past else "approved"
                            # Đánh dấu màu đỏ trên lịch rảnh nếu tương lai
                            sched[dt] = "red"
                            sched[dt + STEP] = "red"
                            info = {
                                "booking_id": bk_seq,
                                "origin": dt,
                                "shifts": 2,
                                "status_id": sid,
                                "status": st_txt,
                                "fixed": tid,
                                "mode": fs["mode"],
                                "uid": fs["uid"],
                                "code": fs["code"],
                                "prog": fs["prog"],
                            }
                            # Đôi khi tuần tương lai bị đỏ nhưng chưa sinh booking (mô phỏng lookback)
                            if is_past or rng.random() < 0.85:
                                bks.setdefault(dt, []).append(info)
                                bks.setdefault(dt + STEP, []).append(info)
                        elif (wd, m) in regular_slots:
                            is_past = dt < now
                            # Quá khứ: 80% đã hoàn thành lớp HV thường (bằng chứng đã dạy)
                            # Tương lai: 25% có booking approved HV thường, 4% chờ duyệt (pending)
                            if is_past and rng.random() < 0.80:
                                bk_seq += 1
                                info = {
                                    "booking_id": bk_seq, "origin": dt, "shifts": 2,
                                    "status_id": 5, "status": "completed",
                                    "fixed": None, "mode": "", "uid": f"{40000 + (bk_seq % 900)}",
                                    "code": f"HV{40000 + (bk_seq % 900)}", "prog": "English Junior 45M",
                                }
                                sched[dt] = "blue"
                                sched[dt + STEP] = "blue"
                                bks.setdefault(dt, []).append(info)
                                bks.setdefault(dt + STEP, []).append(info)
                            elif (not is_past) and rng.random() < 0.28:
                                bk_seq += 1
                                pending = rng.random() < 0.14
                                info = {
                                    "booking_id": bk_seq, "origin": dt, "shifts": 2,
                                    "status_id": 2 if pending else 4,
                                    "status": "pending" if pending else "approved",
                                    "fixed": None, "mode": "", "uid": f"{40000 + (bk_seq % 900)}",
                                    "code": f"HV{40000 + (bk_seq % 900)}", "prog": "English Junior 45M",
                                }
                                sched[dt] = "blue"
                                sched[dt + STEP] = "blue"
                                bks.setdefault(dt, []).append(info)
                                bks.setdefault(dt + STEP, []).append(info)

            self.teacher_schedules[tid] = sched
            self.teacher_bookings[tid] = bks

    def _build_radar_world(self, rng):
        """Tạo 7 booking đang chờ GV bù rate trong hôm nay (gom thành 3 khung giờ vàng)."""
        today = date.today()
        slots_spec = [
            (19, 0, 19, 45, 45, "English Junior 45M", 3),
            (20, 0, 20, 45, 45, "IELTS Foundation 60M", 2),
            (20, 30, 20, 55, 25, "English Kids Fast 25M (1 ca)", 2),
        ]
        for h1, m1, h2, m2, mins, prog, count in slots_spec:
            st = datetime(today.year, today.month, today.day, h1, m1)
            en = datetime(today.year, today.month, today.day, h2, m2)
            for _ in range(count):
                self.booking_seq += 1
                bid = str(self.booking_seq)
                self.radar_bookings[bid] = {
                    "id": bid,
                    "start": st,
                    "end": en,
                    "mins": mins,
                    "program": prog,
                    "student_code": f"HV{rng.randint(60001, 69999)}",
                    "teacher_id": "0",
                    "teacher_name": "",
                    "status": "open",   # open | assigned | locked
                    "csrf": uuid.uuid4().hex[:16],
                    "record_number": 1,
                }

        # Nạp sẵn 5 ca hủy lịch sử đầu ngày để bảng History không trống
        vn_teachers = [t for t in self.teachers.values() if t["nationality"] == "Vietnamese"]
        samples = [
            ("student_100", 19, 0, 19, 45, 45),
            ("ops_fake", 19, 0, 19, 45, 45),
            ("student_50", 20, 0, 20, 45, 45),
            ("teacher_cancel", 20, 0, 20, 45, 45),
            ("zero_comp", 20, 30, 20, 55, 25),
        ]
        for kind, h1, m1, h2, m2, mins in samples:
            t = rng.choice(vn_teachers)
            st = datetime(today.year, today.month, today.day, h1, m1)
            en = datetime(today.year, today.month, today.day, h2, m2)
            self._append_cancel_record(kind, t, st, en, mins, add_to_sub_pool=False, seed_init=True)

    def _append_cancel_record(self, kind, teacher, st, en, mins, add_to_sub_pool=True, race_taken=False, seed_init=False):
        self.cancel_seq += 1
        cbid = str(self.cancel_seq)
        if kind == "student_100":
            status_txt, note, inc, rev = "Hủy do học viên", "100% Compensation", 240000, 240000
        elif kind == "student_50":
            status_txt, note, inc, rev = "Hủy do học viên", "50% Compensation", 0, 120000
        elif kind == "ops_fake":
            # Kịch bản nghiệp vụ then chốt: text vẫn ghi "Hủy do học viên" nhưng Revenue = 0, Income > 0!
            status_txt, note, inc, rev = "Hủy do học viên", "100% Compensation", 240000, 0
        elif kind == "teacher_cancel":
            status_txt, note, inc, rev = "Hủy do giáo viên", "No Compensation", 0, 0
        elif kind == "zero_comp":
            status_txt, note, inc, rev = "Hủy do học viên", "0% Compensation", 0, 0
        else:  # pending_money
            status_txt, note, inc, rev = "Hủy do học viên", "", 0, 0

        rec = {
            "bid": cbid,
            "created_at": datetime.now().strftime("%H:%M:%S"),
            "start": st,
            "end": en,
            "start_iso": st.strftime("%Y-%m-%d %H:%M"),
            "end_iso": en.strftime("%Y-%m-%d %H:%M"),
            "mins": mins,
            "teacher_id": str(teacher["id"]),
            "teacher_name": teacher["name"],
            "nationality": teacher["nationality"],
            "status_text": status_txt,
            "note": note,
            "income": inc,
            "revenue": rev,
            "kind": kind,
        }
        self.cancelled_feed.insert(0, rec)
        if len(self.cancelled_feed) > 80:
            self.cancelled_feed = self.cancelled_feed[:80]

        if add_to_sub_pool:
            skey = (st.strftime("%Y-%m-%d %H:%M"), en.strftime("%Y-%m-%d %H:%M"), mins)
            tag_nat = "" if teacher["nationality"] == "Vietnamese" else f" ({teacher['nationality'].upper()})"
            item = {
                "id": str(teacher["id"]),
                "text": f"{teacher['name']} - BÙ RATE {mins} MINS{tag_nat}",
                "added_at": time.time(),
                "race_taken": race_taken,
                "assigned": False,
            }
            lst = self.slot_sub_pool.setdefault(skey, [])
            lst[:] = [x for x in lst if x["id"] != item["id"]]
            lst.insert(0, item)

        if not seed_init:
            self.record_server_event(
                "info",
                f"Sự kiện hủy #{cbid} ({st:%H:%M}-{en:%H:%M}, {mins}m): GV {teacher['name']} | {status_txt} | Inc={inc:,} Rev={rev:,}",
            )
        return rec

    def inject_scenario(self, scenario, slot_choice=None):
        """Kích hoạt kịch bản mô phỏng trực tiếp từ UI (để quay portfolio)."""
        with self.lock:
            open_bks = [b for b in self.radar_bookings.values() if b["status"] == "open"]
            assigned_bks = [b for b in self.radar_bookings.values() if b["status"] == "assigned"]

            if scenario == "add_booking":
                today = date.today()
                choices = [
                    (19, 0, 19, 45, 45, "English Junior 45M"),
                    (20, 0, 20, 45, 45, "IELTS Foundation 60M"),
                    (20, 30, 20, 55, 25, "English Kids Fast 25M (1 ca)"),
                ]
                h1, m1, h2, m2, mins, prog = self.rng.choice(choices)
                st = datetime(today.year, today.month, today.day, h1, m1)
                en = datetime(today.year, today.month, today.day, h2, m2)
                self.booking_seq += 1
                bid = str(self.booking_seq)
                self.radar_bookings[bid] = {
                    "id": bid, "start": st, "end": en, "mins": mins, "program": prog,
                    "student_code": f"HV{self.rng.randint(60001, 69999)}",
                    "teacher_id": "0", "teacher_name": "", "status": "open",
                    "csrf": uuid.uuid4().hex[:16], "record_number": 1,
                }
                self.record_server_event("info", f"Thêm booking mới #{bid} ({st:%H:%M}-{en:%H:%M}, {mins}m) vào hàng chờ.")
                return {"ok": True, "bid": bid, "msg": f"Đã thêm booking #{bid} ({st:%H:%M}-{en:%H:%M}, {mins}m)"}

            if scenario == "ops_remove":
                if not assigned_bks:
                    return {"ok": False, "msg": "Chưa có booking nào đã gán GV để mô phỏng Ops gỡ."}
                b = self.rng.choice(assigned_bks)
                old_name = b["teacher_name"]
                b["teacher_id"] = "0"
                b["teacher_name"] = ""
                b["status"] = "open"
                b["record_number"] += 1
                self.record_server_event("warn", f"Ops thủ công đã GỠ GV {old_name} khỏi booking #{b['id']}!")
                return {"ok": True, "msg": f"Ops đã gỡ GV {old_name} khỏi booking #{b['id']} — Radar sẽ tự phát hiện & cấm tạm GV."}

            if not open_bks:
                # Tự tạo thêm 1 booking mở để demo không bị tắc
                res_new = self.inject_scenario("add_booking")
                open_bks = [self.radar_bookings[res_new["bid"]]]

            target_b = self.rng.choice(open_bks)
            if slot_choice:
                for b in open_bks:
                    if f"{b['start']:%H:%M}-{b['end']:%H:%M}|{b['mins']}" == slot_choice:
                        target_b = b
                        break

            vn_teachers = [t for t in self.teachers.values() if t["nationality"] == "Vietnamese"]
            # Chọn GV chưa có trong sub pool gần đây
            recent_tids = {r["teacher_id"] for r in self.cancelled_feed[:6]}
            pool = [t for t in vn_teachers if str(t["id"]) not in recent_tids] or vn_teachers
            teacher = self.rng.choice(pool)

            race_taken = (scenario == "race_loss")
            cancel_kind = "student_100" if scenario == "race_loss" else scenario
            rec = self._append_cancel_record(
                cancel_kind, teacher, target_b["start"], target_b["end"], target_b["mins"],
                add_to_sub_pool=True, race_taken=race_taken,
            )
            return {
                "ok": True,
                "msg": f"Đã bắn sự kiện [{scenario}] cho GV {teacher['name']} ({target_b['start']:%H:%M}-{target_b['end']:%H:%M}, {target_b['mins']}m)",
                "cancel_id": rec["bid"],
            }

    # --- Mock API handlers ---
    def api_get_teachers(self, start_dt, program_id, page=1, page_size=12):
        with self.lock:
            matched = []
            for t in self.teachers.values():
                if program_id and program_id not in t["programs"]:
                    continue
                st = self.teacher_schedules[t["id"]].get(start_dt, "none")
                if st in ("gray", "blue", "red"):
                    matched.append({
                        "id": t["id"], "name": t["name"], "gender": t["gender"],
                        "nationality": t["nationality"], "group": t["group"],
                        "region": t["region"], "score": t["score"],
                    })
            matched.sort(key=lambda x: x["id"])
            i0 = (page - 1) * page_size
            return matched[i0:i0 + page_size]

    def api_get_free_shifts(self, tid, monday_date):
        with self.lock:
            sched = self.teacher_schedules.get(int(tid), {})
            start_dt = datetime(monday_date.year, monday_date.month, monday_date.day)
            end_dt = start_dt + timedelta(days=7)
            out = []
            for dt, state in sched.items():
                if start_dt <= dt < end_dt and state != "none":
                    out.append({
                        "start": dt.strftime("%Y-%m-%d %H:%M:%S"),
                        "hasBookingAndStudentPriority": 1 if state == "red" else 0,
                        "noneBooking": 1 if state == "gray" else 0,
                        "hasBookingAndStudent": 1 if state == "blue" else 0,
                    })
            return out

    def api_get_bookings(self, tid, monday_date):
        with self.lock:
            bks = self.teacher_bookings.get(int(tid), {})
            start_dt = datetime(monday_date.year, monday_date.month, monday_date.day)
            end_dt = start_dt + timedelta(days=7)
            seen = set()
            out = []
            for dt, lst in bks.items():
                if not (start_dt <= dt < end_dt):
                    continue
                for b in lst:
                    if b["booking_id"] in seen:
                        continue
                    seen.add(b["booking_id"])
                    sh_cls = {1: "one-shiff", 2: "two-shiff", 3: "three-shiff"}.get(b["shifts"], "two-shiff")
                    out.append({
                        "start": b["origin"].strftime("%Y-%m-%dT%H:%M:%S+07:00"),
                        "classNames": sh_cls,
                        "statusList": [{"status_id": b["status_id"]}],
                    })
            return out

    def api_get_session_info(self, tid, start_dt):
        with self.lock:
            lst = self.teacher_bookings.get(int(tid), {}).get(start_dt, [])
            out = []
            for b in lst:
                if b["origin"] == start_dt:
                    out.append({
                        "booking_id": b["booking_id"], "fixed": b["fixed"], "mode": b["mode"],
                        "status": b["status"], "uid": b["uid"], "code": b["code"], "prog": b["prog"],
                    })
            return out

    def api_student_priority(self, uid, pid):
        with self.lock:
            return list(self.student_priorities.get((str(uid), str(pid)), []))

    def api_radar_booking_list(self, booking_id=None, status=None, teacher_id=None):
        with self.lock:
            if booking_id:
                b = self.radar_bookings.get(str(booking_id))
                if not b:
                    return {"items": []}
                return {"items": [{
                    "id": b["id"],
                    "start": b["start"].strftime("%Y-%m-%d %H:%M"),
                    "end": b["end"].strftime("%Y-%m-%d %H:%M"),
                    "mins": b["mins"],
                    "program": b["program"],
                    "student_code": b["student_code"],
                    "status": b["status"],
                }]}
            if str(status) == "7":
                rows = []
                for r in self.cancelled_feed:
                    if teacher_id and str(r["teacher_id"]) != str(teacher_id):
                        continue
                    rows.append({
                        "bid": r["bid"],
                        "created_at": r["created_at"],
                        "start": r["start_iso"],
                        "end": r["end_iso"],
                        "mins": r["mins"],
                        "teacher_id": r["teacher_id"],
                        "teacher_name": r["teacher_name"],
                        "status_text": r["status_text"],
                        "note": r["note"],
                        "income": r["income"],
                        "revenue": r["revenue"],
                    })
                return {"items": rows[:30]}
            return {"items": []}

    def api_radar_update_form(self, bid):
        with self.lock:
            b = self.radar_bookings.get(str(bid))
            if not b:
                return {"error": "Booking không tồn tại"}
            b["csrf"] = uuid.uuid4().hex[:16]
            return {
                "booking_id": b["id"],
                "csrf": b["csrf"],
                "record_number": str(b["record_number"]),
                "current_teacher_id": str(b["teacher_id"]),
                "status": b["status"],
            }

    def api_radar_follow_schedule(self, rep_id):
        with self.lock:
            b = self.radar_bookings.get(str(rep_id))
            if not b:
                return {"results": []}
            skey = (b["start"].strftime("%Y-%m-%d %H:%M"), b["end"].strftime("%Y-%m-%d %H:%M"), b["mins"])
            now = time.time()
            lst = self.slot_sub_pool.get(skey, [])
            # Loại bỏ các mục quá 120s hoặc đã gán thành công
            lst[:] = [x for x in lst if (not x["assigned"]) and (now - x["added_at"] < 120)]
            return {"results": [{"id": x["id"], "text": x["text"]} for x in lst]}

    def api_radar_assign(self, bid, tid, csrf, rec_num):
        with self.lock:
            b = self.radar_bookings.get(str(bid))
            if not b:
                return {"success": False, "message": "Booking không tồn tại"}
            if b["status"] != "open" or b["teacher_id"] != "0":
                return {"success": False, "message": "Trạng thái của booking không được phép thay đổi (đã có giáo viên)"}
            if csrf != b["csrf"]:
                return {"success": False, "message": "CSRF token không hợp lệ hoặc đã hết hạn"}

            skey = (b["start"].strftime("%Y-%m-%d %H:%M"), b["end"].strftime("%Y-%m-%d %H:%M"), b["mins"])
            sub_item = next((x for x in self.slot_sub_pool.get(skey, []) if x["id"] == str(tid)), None)
            if sub_item and sub_item.get("race_taken"):
                sub_item["assigned"] = True
                return {"success": False, "message": "Giáo viên đang bận / vừa được process khác gán trước 0.04s"}
            if sub_item and sub_item.get("assigned"):
                return {"success": False, "message": "Giáo viên đang bận ở một booking khác trong khung giờ này"}

            t = self.teachers.get(int(tid)) if str(tid).isdigit() else None
            tname = t["name"] if t else f"GV-{tid}"
            b["teacher_id"] = str(tid)
            b["teacher_name"] = tname
            b["status"] = "assigned"
            b["record_number"] += 1
            if sub_item:
                sub_item["assigned"] = True
            self.record_server_event("ok", f"Mock Server ghi nhận gán thành công GV {tname} (#{tid}) -> Booking #{bid}.")
            return {"success": True, "message": "Gán giáo viên thành công", "teacher_name": tname}



    # --- Live API Trace & Interactive Company Dashboard Helpers ---
    def record_trace(self, caller, method, path_qs, status_code, ms, req_body=None, resp_obj=None):
        try:
            resp_str = json.dumps(resp_obj, ensure_ascii=False) if resp_obj is not None else ""
        except Exception:
            resp_str = str(resp_obj)
        preview = (resp_str[:120] + "…") if len(resp_str) > 120 else resp_str
        full_str = (resp_str[:4000] + "\n... (đã rút gọn)") if len(resp_str) > 4000 else resp_str
        try:
            req_str = json.dumps(req_body, ensure_ascii=False) if req_body else ""
        except Exception:
            req_str = str(req_body or "")
        with self.metrics_lock:
            self.trace_seq += 1
            self.api_trace.appendleft({
                "id": self.trace_seq,
                "time": datetime.now().strftime("%H:%M:%S.%f")[:11],
                "caller": caller or "External",
                "method": method,
                "path": path_qs,
                "status": int(status_code),
                "ms": round(float(ms), 1),
                "req": req_str,
                "preview": preview,
                "full": full_str,
            })

    def get_trace(self):
        with self.metrics_lock:
            return list(self.api_trace)

    def company_overview(self):
        with self.lock:
            today = date.today()
            cur_mon = week_monday(today)
            base_mon = cur_mon - timedelta(days=21)
            weeks = []
            for w in range(7):
                m = base_mon + timedelta(days=7 * w)
                sun = m + timedelta(days=6)
                diff = (m - cur_mon).days // 7
                if diff == 0:
                    tag = "Tuần hiện tại"
                elif diff < 0:
                    tag = f"Quá khứ ({diff} tuần)"
                else:
                    tag = f"Tương lai (+{diff} tuần)"
                weeks.append({
                    "monday": m.strftime("%Y-%m-%d"),
                    "label": f"{tag} · {m:%d/%m} – {sun:%d/%m}",
                })

            teachers = sorted(self.teachers.values(), key=lambda x: x["id"])
            bookings = []
            for b in sorted(self.radar_bookings.values(), key=lambda x: (x["status"] != "open", x["start"], x["id"])):
                bookings.append({
                    "id": b["id"],
                    "start": b["start"].strftime("%Y-%m-%d %H:%M"),
                    "end": b["end"].strftime("%Y-%m-%d %H:%M"),
                    "slot_label": f"{b['start']:%H:%M}–{b['end']:%H:%M} ({b['mins']}m)",
                    "mins": b["mins"],
                    "program": b["program"],
                    "student_code": b["student_code"],
                    "teacher_id": b["teacher_id"],
                    "teacher_name": b["teacher_name"],
                    "status": b["status"],
                })

            cancels = []
            for r in self.cancelled_feed[:25]:
                v, det = classify_cancel_rule(r["status_text"], r["note"], r["income"], r["revenue"])
                cancels.append({
                    "bid": r["bid"],
                    "created_at": r["created_at"],
                    "slot": f"{r['start']:%H:%M}–{r['end']:%H:%M} ({r['mins']}m)",
                    "teacher_id": r["teacher_id"],
                    "teacher_name": r["teacher_name"],
                    "status_text": r["status_text"],
                    "note": r["note"],
                    "income": r["income"],
                    "revenue": r["revenue"],
                    "verdict": v,
                    "detail": det,
                })

            priorities = []
            for (uid, pid), rows in sorted(self.student_priorities.items()):
                pname = PROG_BY_ID.get(str(pid), {}).get("name", f"Program #{pid}")
                for r in rows:
                    priorities.append({
                        "uid": uid,
                        "code": f"HV{uid}",
                        "pid": pid,
                        "program": pname,
                        "days": ", ".join(r.get("days") or []),
                        "time": r.get("time", ""),
                        "teacher_name": r.get("name", ""),
                        "kind": r.get("kind", "ops"),
                        "ops": r.get("ops", ""),
                        "show": bool(r.get("show", False)),
                    })

            slots_presets = [
                {"key": "19:00-19:45|45", "label": "19:00–19:45 (45m · English Junior 45M)", "h1": 19, "m1": 0, "h2": 19, "m2": 45, "mins": 45, "program": "English Junior 45M"},
                {"key": "20:00-20:45|45", "label": "20:00–20:45 (45m · IELTS Foundation 60M)", "h1": 20, "m1": 0, "h2": 20, "m2": 45, "mins": 45, "program": "IELTS Foundation 60M"},
                {"key": "20:30-20:55|25", "label": "20:30–20:55 (25m · English Kids Fast 25M)", "h1": 20, "m1": 30, "h2": 20, "m2": 55, "mins": 25, "program": "English Kids Fast 25M (1 ca)"},
            ]

            return {
                "seed": self.seed,
                "current_monday": cur_mon.strftime("%Y-%m-%d"),
                "weeks": weeks,
                "teachers": teachers,
                "bookings": bookings,
                "cancels": cancels,
                "priorities": priorities,
                "slots_presets": slots_presets,
            }

    def company_teacher_week(self, tid, monday_date):
        with self.lock:
            tid_int = int(tid)
            t = self.teachers.get(tid_int)
            if not t:
                return {"error": "Không tìm thấy giáo viên"}
            sched = self.teacher_schedules.get(tid_int, {})
            bks = self.teacher_bookings.get(tid_int, {})
            days = []
            for wd in range(7):
                d = monday_date + timedelta(days=wd)
                days.append({
                    "wd": wd,
                    "label": WD_LABEL[wd],
                    "date": d.strftime("%Y-%m-%d"),
                    "short": d.strftime("%d/%m"),
                })
            times = [f"{m // 60:02d}:{m % 60:02d}" for m in range(8 * 60, 22 * 60, 30)]
            cells = {}
            for d_info in days:
                d = datetime.strptime(d_info["date"], "%Y-%m-%d").date()
                for tm in times:
                    hh, mm = int(tm[:2]), int(tm[3:])
                    dt = datetime(d.year, d.month, d.day, hh, mm)
                    st = sched.get(dt, "none")
                    blist = bks.get(dt, [])
                    top = blist[0] if blist else None
                    key = f"{d_info['date']} {tm}"
                    cells[key] = {
                        "state": st,
                        "mode": top.get("mode", "") if top else "",
                        "status": top.get("status", "") if top else "",
                        "code": top.get("code", "") if top else "",
                        "prog": top.get("prog", "") if top else "",
                        "booking_id": top.get("booking_id") if top else None,
                    }
            return {
                "teacher": t,
                "monday": monday_date.strftime("%Y-%m-%d"),
                "days": days,
                "times": times,
                "cells": cells,
            }

    def company_toggle_cell(self, tid, dt_iso, target="cycle"):
        with self.lock:
            tid_int = int(tid)
            t = self.teachers.get(tid_int)
            if not t:
                return {"ok": False, "msg": "Không tìm thấy giáo viên"}
            dt = datetime.strptime(dt_iso[:16], "%Y-%m-%d %H:%M")
            sched = self.teacher_schedules.setdefault(tid_int, {})
            bks = self.teacher_bookings.setdefault(tid_int, {})
            cur_st = sched.get(dt, "none")
            cur_bks = bks.get(dt, [])
            cur_mode = cur_bks[0].get("mode", "") if cur_bks else ""

            if target == "cycle":
                if cur_st == "none":
                    target = "gray"
                elif cur_st == "gray":
                    target = "red_show"
                elif cur_st == "red" and cur_mode != "hide":
                    target = "red_hide_ops"
                else:
                    target = "none"

            # Xóa booking cũ dính vào ô này (nếu có)
            old_ids = {b["booking_id"] for b in bks.get(dt, [])}
            if old_ids:
                for k_dt in list(bks.keys()):
                    bks[k_dt] = [b for b in bks[k_dt] if b["booking_id"] not in old_ids]
                    if not bks[k_dt]:
                        del bks[k_dt]

            label_vi = ""
            if target == "none":
                sched[dt] = "none"
                label_vi = "Đóng lịch (trống)"
            elif target == "gray":
                sched[dt] = "gray"
                label_vi = "Mở lịch rảnh (Xám)"
            elif target in ("red_show", "red_hide_ops", "red_hide_sys"):
                sched[dt] = "red"
                is_past = dt < datetime.now()
                mode = "show" if target == "red_show" else "hide"
                src_kind = "system" if target == "red_hide_sys" else "ops"
                self.booking_seq += 1
                uid = str(59000 + (self.booking_seq % 900))
                info = {
                    "booking_id": self.booking_seq,
                    "origin": dt,
                    "shifts": 1,
                    "status_id": 5 if is_past else 4,
                    "status": "completed" if is_past else "approved",
                    "fixed": tid_int,
                    "mode": mode,
                    "uid": uid,
                    "code": f"HV{uid}",
                    "prog": "English Junior 45M",
                }
                bks.setdefault(dt, []).append(info)
                if mode == "hide":
                    self.student_priorities.setdefault((uid, "102"), []).append({
                        "days": [WD_LABEL[dt.weekday()]],
                        "time": dt.strftime("%H:%M"),
                        "name": t["name"],
                        "kind": src_kind,
                        "ops": "Hệ thống" if src_kind == "system" else "Ops. Demo Admin",
                        "show": False,
                    })
                label_vi = "HV cố định (Show)" if mode == "show" else f"HV cố định (Hide · {'Hệ thống' if src_kind == 'system' else 'Ops'})"
            else:
                return {"ok": False, "msg": "Trạng thái không hợp lệ"}

            FINDER_GCACHE.pop(tid_int, None)
            FINDER_PCACHE.clear()
            self.record_server_event("info", f"[Company Portal] Sửa lịch GV {t['name']} (#{tid_int}) lúc {dt:%d/%m %H:%M} → {label_vi}")
            return {"ok": True, "msg": f"Đã đổi ô {dt:%d/%m %H:%M} của {t['name']} → {label_vi}"}

    def company_ops_action(self, action, payload):
        with self.lock:
            today = date.today()
            slot_map = {
                "19:00-19:45|45": (19, 0, 19, 45, 45, "English Junior 45M"),
                "20:00-20:45|45": (20, 0, 20, 45, 45, "IELTS Foundation 60M"),
                "20:30-20:55|25": (20, 30, 20, 55, 25, "English Kids Fast 25M (1 ca)"),
            }
            if action == "create_booking":
                skey = payload.get("slot") or "19:00-19:45|45"
                h1, m1, h2, m2, mins, prog = slot_map.get(skey, slot_map["19:00-19:45|45"])
                st = datetime(today.year, today.month, today.day, h1, m1)
                en = datetime(today.year, today.month, today.day, h2, m2)
                self.booking_seq += 1
                bid = str(self.booking_seq)
                stu = (payload.get("student_code") or "").strip() or f"HV{self.rng.randint(60001, 69999)}"
                self.radar_bookings[bid] = {
                    "id": bid, "start": st, "end": en, "mins": mins, "program": prog,
                    "student_code": stu, "teacher_id": "0", "teacher_name": "",
                    "status": "open", "csrf": uuid.uuid4().hex[:16], "record_number": 1,
                }
                self.record_server_event("info", f"[Company Portal] Ops tạo booking #{bid} ({st:%H:%M}–{en:%H:%M}, {mins}m · {stu}).")
                return {"ok": True, "bid": bid, "msg": f"Đã tạo booking #{bid} ({st:%H:%M}–{en:%H:%M}) trên Dashboard công ty."}

            if action == "remove_teacher":
                bid = str(payload.get("booking_id") or "")
                b = self.radar_bookings.get(bid)
                if not b or b["status"] != "assigned":
                    return {"ok": False, "msg": "Booking này hiện chưa có giáo viên để gỡ."}
                old_name = b["teacher_name"]
                b["teacher_id"] = "0"
                b["teacher_name"] = ""
                b["status"] = "open"
                b["record_number"] += 1
                self.record_server_event("warn", f"[Company Portal] Ops thủ công GỠ GV {old_name} khỏi booking #{bid}!")
                return {"ok": True, "msg": f"Đã gỡ GV {old_name} khỏi booking #{bid}. Radar sẽ tự phát hiện & cấm tạm GV."}

            if action == "cancel_session":
                skey = payload.get("slot") or "19:00-19:45|45"
                h1, m1, h2, m2, mins, _ = slot_map.get(skey, slot_map["19:00-19:45|45"])
                st = datetime(today.year, today.month, today.day, h1, m1)
                en = datetime(today.year, today.month, today.day, h2, m2)
                kind = payload.get("kind") or "student_100"
                tid_raw = str(payload.get("teacher_id") or "").strip()
                teacher = self.teachers.get(int(tid_raw)) if tid_raw.isdigit() else None
                if not teacher:
                    vn = [t for t in self.teachers.values() if t["nationality"] == "Vietnamese"]
                    recent = {r["teacher_id"] for r in self.cancelled_feed[:6]}
                    pool = [t for t in vn if str(t["id"]) not in recent] or vn
                    teacher = self.rng.choice(pool)
                race_taken = (kind == "race_loss")
                cancel_kind = "student_100" if race_taken else kind
                rec = self._append_cancel_record(
                    cancel_kind, teacher, st, en, mins,
                    add_to_sub_pool=True, race_taken=race_taken,
                )
                return {
                    "ok": True,
                    "cancel_id": rec["bid"],
                    "msg": f"Đã ghi nhận ca hủy #{rec['bid']} ({kind}) · GV {teacher['name']} · {st:%H:%M}–{en:%H:%M}",
                }

            return {"ok": False, "msg": "Hành động không hỗ trợ"}


MOCK = MockDashboard(seed=42)
LAST_UI_ACTIVITY = time.time()
SERVER_BASE_URL = "http://127.0.0.1:8080"


# =====================================================================================
#  TOOL 1+2: TÌM GIÁO VIÊN CỐ ĐỊNH + ĐIỀU TỐC THÍCH ỨNG (từ kyna_app & kyna_teacher_finder)
# =====================================================================================
class AdaptiveController:
    """Điều tốc thích ứng thật: bắt đầu 2 req/s, tăng dần khi ổn; gặp 429 thì giảm nửa,
    hạ trần, tạm dừng theo cấp số nhân rồi hồi phục dần."""

    def __init__(self):
        self.lock = threading.Lock()
        self.rate = 2.0
        self.ceil = 4.0
        self.user_ceil = 4.0
        self.next_slot = 0.0
        self.pause_until = 0.0
        self.ok_run = 0
        self.blocks = 0
        self.sent = 0
        self.msg = ""
        self.slowed = False
        self.stop = False
        # Bản demo dùng base_pause = 6s (thực tế 30s) để tiện quay video kiểm chứng
        self.base_pause = 6.0
        self.history = deque(maxlen=40)

    def configure(self, ceil):
        with self.lock:
            self.user_ceil = max(0.5, float(ceil))
            self.ceil = self.user_ceil
            self.rate = min(2.0, self.ceil)
            self.next_slot = 0.0
            self.pause_until = 0.0
            self.ok_run = 0
            self.blocks = 0
            self.sent = 0
            self.msg = ""
            self.slowed = False
            self.stop = False
            self.history.clear()
            self.history.appendleft(f"{datetime.now():%H:%M:%S} · Khởi động ở {self.rate:.1f} req/s (trần {self.ceil:.1f} req/s)")

    def wait_turn(self):
        while True:
            if self.stop:
                raise RuntimeError("Người dùng đã dừng quét")
            with self.lock:
                now = time.time()
                if now < self.pause_until:
                    wait, reserved = min(0.5, self.pause_until - now), False
                else:
                    slot = max(now, self.next_slot)
                    self.next_slot = slot + random.uniform(0.85, 1.15) / self.rate
                    wait, reserved = slot - now, True
                    self.sent += 1
            if wait > 0:
                time.sleep(wait)
            if reserved:
                return

    def ok(self):
        with self.lock:
            self.ok_run += 1
            if self.ok_run % 25 == 0:
                old = self.rate
                self.rate = min(self.ceil, round(self.rate + 0.5, 2))
                if self.ok_run % 100 == 0:
                    self.ceil = min(self.user_ceil, round(self.ceil + 0.25, 2))
                if self.rate > old:
                    self.history.appendleft(f"{datetime.now():%H:%M:%S} · Hệ thống ổn định ({self.ok_run} req OK) → tăng lên {self.rate:.1f} req/s")
                if self.ok_run >= 80:
                    self.blocks = max(0, self.blocks - 1)

    def throttle(self, why, retry_after=0):
        with self.lock:
            now = time.time()
            if now < self.pause_until:
                return
            self.blocks += 1
            self.ok_run = 0
            self.slowed = True
            self.msg = why
            pause = max(float(retry_after or 0), min(self.base_pause * (2 ** (self.blocks - 1)), 60.0))
            self.pause_until = now + pause
            self.ceil = max(0.5, round(min(self.ceil, self.rate * 0.75), 2))
            self.rate = max(0.5, round(self.rate * 0.5, 2))
            self.history.appendleft(
                f"{datetime.now():%H:%M:%S} · Gặp {why} (lần {self.blocks}) → giảm còn {self.rate:.1f} req/s, hạ trần {self.ceil:.1f}, tạm dừng {int(pause)}s"
            )


FINDER_CTRL = AdaptiveController()
FINDER_JOBS = {}
FINDER_GCACHE = {}
FINDER_PCACHE = {}


def finder_fetch_json(path, params=None):
    url = SERVER_BASE_URL + path + (("?" + urlencode(params)) if params else "")
    for _ in range(10):
        FINDER_CTRL.wait_turn()
        try:
            with urlopen(Request(url, headers={"Accept": "application/json", "X-Caller": "Tool-1 Finder"}), timeout=10) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except HTTPError as e:
            if e.code in (429, 500, 502, 503, 504):
                ra = 0
                try:
                    ra = int(e.headers.get("Retry-After") or 0)
                except ValueError:
                    pass
                FINDER_CTRL.throttle(f"HTTP {e.code}", ra)
                continue
            raise RuntimeError(f"HTTP {e.code} khi gọi {path}")
        except (URLError, OSError):
            FINDER_CTRL.throttle("lỗi kết nối")
            continue
        finally:
            pass
    raise RuntimeError("Mock server liên tục quá tải.")


def finder_fetch_ok(path, params=None):
    data = finder_fetch_json(path, params)
    FINDER_CTRL.ok()
    return data


def finder_collect_slot(start_dt, program_id, workers=4):
    found = {}
    page = 1
    while page <= 20:
        batch_pages = list(range(page, min(page + workers, 21)))
        with ThreadPoolExecutor(workers) as ex:
            results = list(ex.map(
                lambda p: finder_fetch_ok("/mock/api/get-teachers", {
                    "start": start_dt.strftime("%Y-%m-%dT%H:%M:%S"),
                    "program_id": program_id,
                    "page": p,
                }),
                batch_pages,
            ))
        added = 0
        for ts in results:
            for t in ts:
                if t["id"] not in found:
                    found[t["id"]] = t
                    added += 1
        if not added:
            break
        page += workers
    return found


def finder_fetch_week(tid, monday, cache):
    key = ("w", tid, monday)
    if key not in cache:
        data = finder_fetch_ok("/mock/api/get-free-shifts", {
            "teacher_id": tid,
            "start": monday.strftime("%Y-%m-%d"),
        })
        slots = {}
        for e in data:
            dt = datetime.strptime(e["start"], "%Y-%m-%d %H:%M:%S")
            if e.get("hasBookingAndStudentPriority"):
                slots[dt] = "red"
            elif e.get("noneBooking"):
                slots[dt] = "gray"
            elif e.get("hasBookingAndStudent"):
                slots[dt] = "blue"
            else:
                slots[dt] = "none"
        cache[key] = slots
    return cache[key]


def finder_book_week(tid, monday, cache):
    key = ("b", tid, monday)
    if key not in cache:
        sh_map = {"one": 1, "two": 2, "three": 3, "four": 4}
        data = finder_fetch_ok("/mock/api/get-bookings", {
            "teacher_id": tid,
            "start": monday.strftime("%Y-%m-%d"),
        })
        cells = {}
        for e in data:
            st = datetime.strptime(e["start"][:19], "%Y-%m-%dT%H:%M:%S")
            m = re.search(r"(\w+)-shiff", str(e.get("classNames") or ""))
            n = sh_map.get(m.group(1), 1) if m else 1
            for x in e.get("statusList") or []:
                sid = int(x.get("status_id") or 0)
                for i in range(n):
                    lst = cells.setdefault(st + STEP * i, [])
                    if (st, sid) not in lst:
                        lst.append((st, sid))
        cache[key] = cells
    return cache[key]


def finder_cell_bookings(tid, origin, cache):
    key = ("i", tid, origin)
    if key not in cache:
        cache[key] = finder_fetch_ok("/mock/api/get-session-info", {
            "teacher_id": tid,
            "start": origin.strftime("%Y-%m-%dT%H:%M:%S"),
        })
    return cache[key]


def finder_occurrences(slots, start_dt, back, fwd, now):
    base = max(datetime(start_dt.year, start_dt.month, start_dt.day), now)
    out = {}
    for s in slots:
        wd, hh, mm = s
        d = now.date() - timedelta(days=(now.date().weekday() - wd) % 7)
        last = datetime(d.year, d.month, d.day, hh, mm)
        if last >= now:
            last -= timedelta(days=7)
        d = base.date() + timedelta(days=(wd - base.date().weekday()) % 7)
        first = datetime(d.year, d.month, d.day, hh, mm)
        if first < base:
            first += timedelta(days=7)
        out[s] = [(last - timedelta(days=7 * k), "past") for k in range(back - 1, -1, -1)] + \
                 [(first + timedelta(days=7 * k), "future") for k in range(fwd)]
    return out


def finder_classify(tid, cell_dt, cache, sids):
    sid_txt = {4: "approved", 5: "completed"}
    rank, notes, found, appr = 0, [], False, True
    for origin, sid in finder_book_week(tid, week_monday(cell_dt.date()), cache).get(cell_dt, []):
        if sid not in sids:
            continue
        found = True
        appr = appr and (sid == 4)
        want = sid_txt.get(sid) if sid in (4, 5) else None
        for b in finder_cell_bookings(tid, origin, cache):
            if want and b["status"] != want:
                continue
            if b["fixed"] == tid:
                k = 2 if b["mode"] == "hide" else 3
                if k == 2:
                    notes.append({
                        "code": b["code"], "uid": b["uid"], "when": cell_dt.strftime("%d/%m %H:%M"),
                        "origin": origin, "prog": b["prog"],
                    })
            else:
                k = 1
            rank = max(rank, k)
    return (("unknown", "normal", "hide", "show")[rank] if found else "none"), notes, appr


def finder_fixed_lookback(tid, cell_dt, cache):
    kinds, notes = set(), []
    for w in (1, 2, 3):
        k, n, _ = finder_classify(tid, cell_dt - timedelta(days=7 * w), cache, (4, 5))
        kinds.add(k)
        notes += n
    return ("show" if "show" in kinds else "hide" if "hide" in kinds else "unknown"), notes


def finder_future_cell(tid, cell_dt, cache):
    k, notes, appr = finder_classify(tid, cell_dt, cache, (1, 2, 3, 4))
    if k == "show":
        return "bad", "HV cố định (Show)", []
    if k == "unknown":
        return "bad", "booking chưa rõ loại", []
    if k == "hide":
        return "ok", "HV cố định (Hide) - cần kiểm tra hồ sơ", notes
    if k == "normal":
        return ("ok", "approved (HV thường)", []) if appr else ("bad", "booking đang chờ duyệt", [])
    x = finder_fetch_week(tid, week_monday(cell_dt.date()), cache).get(cell_dt, "none")
    if x in ("gray", "blue"):
        return "ok", "mở lịch", []
    if x == "red":
        fk, notes = finder_fixed_lookback(tid, cell_dt, cache)
        for n in notes:
            n["when"] = cell_dt.strftime("%d/%m %H:%M") + " (HV tuần trước)"
        if fk == "hide":
            return "ok", "ĐỎ nhưng Hide - cần kiểm tra hồ sơ", notes
        return "bad", "ĐỎ (HV cố định %s)" % ("Show" if fk == "show" else "chưa rõ"), []
    return "bad", "kín", []


def finder_past_cell(tid, cell_dt, cache):
    k, notes, _ = finder_classify(tid, cell_dt, cache, (5,))
    if k == "show":
        return "red", "HV cố định (Show)", []
    if k == "hide":
        return "taught", "đã dạy HV cố định (Hide)", notes
    if k == "normal":
        return "taught", "đã dạy (HV thường)", []
    return "empty", "trống", []


def finder_hide_source(n, default_pid):
    pid = PROG_BY_NAME.get((n.get("prog") or "").lower()) or default_pid
    out = {"pid": pid, "src": "unknown", "txt": "chưa xác định, kiểm tra thủ công"}
    if not n.get("uid"):
        return out
    key = (n["uid"], pid)
    ent = FINDER_PCACHE.get(key)
    if not ent or time.time() - ent[0] > 300:
        rows = finder_fetch_ok("/mock/api/student-priority", {"id": n["uid"], "program_id": pid})
        ent = FINDER_PCACHE[key] = (time.time(), rows)
    day, hm = WD_LABEL[n["origin"].weekday()], n["origin"].strftime("%H:%M")
    for r in ent[1] or []:
        if day in r["days"] and r["time"] == hm and r["name"]:
            if r["kind"] == "system":
                out.update(src="system", txt="Hệ thống gán, có thể lấy")
            else:
                out.update(src="ops", txt=f"Ops cài ({r['ops']}), cân nhắc")
            return out
    return out


def finder_evaluate(t, slots, occ, shifts, cov, proof, need_all, prog_id):
    tid = t["id"]
    ent = FINDER_GCACHE.get(tid)
    if not ent or time.time() - ent[0] > 180:
        ent = FINDER_GCACHE[tid] = (time.time(), {})
    cache = ent[1]
    per, covered, warn = {}, set(), {}
    tot = [0, 0, 0, 0]
    for s in slots:
        cells, red, fok, fn, pok, pn = [], False, 0, 0, 0, 0
        for st, kind in occ[s]:
            if kind != "future":
                continue
            parts, bad = [], False
            for i in range(shifts):
                c = st + STEP * i
                r, txt, nts = finder_future_cell(tid, c, cache)
                parts.append(f"{c:%H:%M} {txt}")
                bad = bad or (r == "bad")
                red = red or ("Show" in txt) or txt.startswith("ĐỎ (")
                for n in nts:
                    warn[(n["code"], n["when"])] = n
            fn += 1
            fok += 0 if bad else 1
            cells.append(f"{st:%d/%m}: " + " | ".join(parts))
            if red:
                break
        ok_f = (not red) and fn > 0 and (fok / float(fn) >= cov)
        if ok_f and proof > 0:
            for st, kind in occ[s]:
                if kind != "past":
                    continue
                parts, taught = [], False
                for i in range(shifts):
                    c = st + STEP * i
                    r, txt, nts = finder_past_cell(tid, c, cache)
                    parts.append(f"{c:%H:%M} {txt}")
                    taught = taught or (r == "taught")
                    if r == "red":
                        red = True
                    for n in nts:
                        warn[(n["code"], n["when"])] = n
                pn += 1
                pok += 1 if (taught and not red) else 0
                cells.append(f"{st:%d/%m} (đã qua): " + " | ".join(parts))
        ok = ok_f and (not red) and pok >= min(proof, pn)
        if ok:
            covered.add(s)
        per[s] = {"l": slot_label(s), "ok": ok, "red": red, "cells": cells}
        tot = [tot[0] + pok, tot[1] + pn, tot[2] + fok, tot[3] + fn]
        if need_all and (not ok) and (not t.get("preferred")):
            break
    if covered or t.get("preferred"):
        for n in warn.values():
            n.update(finder_hide_source(n, prog_id))
    wout = [{k: n.get(k, "") for k in ("code", "uid", "when", "src", "txt", "pid")} for n in warn.values()]
    return {
        "teacher": t, "covered": covered, "per": per,
        "pok": tot[0], "pn": tot[1], "fok": tot[2], "fn": tot[3],
        "gray_ratio": (tot[0] / float(tot[1])) if tot[1] else 0.0,
        "warn": wout,
    }


def cover_plan(results, slots, max_teachers=3):
    remaining = set(slots)
    plan = []
    while remaining and len(plan) < max_teachers:
        best = max(
            results,
            key=lambda r: (len(remaining & r["covered"]), r["gray_ratio"], r["teacher"]["score"]),
            default=None,
        )
        if best is None or not (remaining & best["covered"]):
            break
        plan.append(best)
        remaining -= best["covered"]
    return plan, remaining


def run_finder_job(job, p):
    prog = PROG_BY_ID.get(str(p.get("program", "102")))
    slots = sorted({(int(s["d"]), int(s["t"][:2]), int(s["t"][3:])) for s in p.get("slots", [])})
    if not prog or not slots:
        raise ValueError("Hãy chọn chương trình và tick ít nhất một ngày học.")
    shifts = prog["shifts"]
    FINDER_CTRL.configure(p.get("rate", 4))
    back, fwd, proof = int(p.get("back", 2)), int(p.get("fwd", 2)), int(p.get("proof", 1))
    need_all = str(p.get("strict", "1")) == "1"
    target = int(p.get("target") or 0)
    cov = float(p.get("cov", 0.5))
    now = datetime.now()
    start = datetime.strptime(p.get("start") or now.strftime("%Y-%m-%d"), "%Y-%m-%d")
    occ = finder_occurrences(slots, start, back, fwd, now)

    cand = {}
    for i, s in enumerate(slots, 1):
        job["stage"] = f"Lấy danh sách GV ở khung {slot_label(s)} ({i}/{len(slots)})"
        first_future = occ[s][back][0]
        for tid, t in finder_collect_slot(first_future, prog["id"], workers=4).items():
            cand.setdefault(tid, dict(t, hits=0))["hits"] += 1

    ex_ids, pr_ids = id_set(p.get("exclude")), id_set(p.get("prefer"))
    g = (p.get("gender") or "").lower()
    nats = {n.lower() for n in (p.get("nats") or [])}
    regs = set(p.get("regions") or [])
    minscore = int(p.get("minscore") or 0)

    pool = [
        t for t in cand.values()
        if t["id"] not in ex_ids
        and t["score"] >= minscore
        and (not g or g in t["gender"].lower())
        and (not nats or t["nationality"].lower() in nats)
        and (not regs or t.get("region", "") in regs)
    ]
    for tid in sorted(pr_ids - ex_ids - {t["id"] for t in pool}):
        t = cand.get(tid) or MOCK.teachers.get(tid)
        if t:
            pool.append(dict(t, hits=0))
    for t in pool:
        t["preferred"] = t["id"] in pr_ids
    pool.sort(key=lambda t: (not t["preferred"], -t["hits"], -t["score"]))

    job.update(stage="Kiểm tra lịch & booking của từng GV", done=0, total=len(pool))
    res = []
    good = 0
    stopped = 0
    with ThreadPoolExecutor(6) as ex:
        futs = [ex.submit(finder_evaluate, t, slots, occ, shifts, cov, proof, need_all, prog["id"]) for t in pool]
        for f in as_completed(futs):
            job["done"] += 1
            try:
                r = f.result()
            except Exception:
                continue
            res.append(r)
            if len(r["covered"]) == len(slots):
                good += 1
            if target and good >= target:
                for other in futs:
                    other.cancel()
                stopped = target
                job["stage"] = f"Đã tìm đủ {target} GV, dừng sớm"
                break

    res = [r for r in res if len(r["covered"]) == len(slots) or (not need_all and r["covered"]) or r["teacher"]["preferred"]]
    ratio = lambda a, b: a / float(b) if b else 0.0
    res.sort(key=lambda r: (
        -len(r["covered"]), not r["teacher"]["preferred"],
        -ratio(r["pok"], r["pn"]), -ratio(r["fok"], r["fn"]), -r["teacher"]["score"],
    ))
    plan, rem = cover_plan(res, slots, 3)

    return {
        "job_id": job["id"],
        "program": prog["name"],
        "total": len(slots),
        "pool": len(pool),
        "checked": job["done"],
        "shifts": shifts,
        "stopped": stopped,
        "elapsed": round(time.time() - job["t0"], 2),
        "sent": FINDER_CTRL.sent,
        "scan": [
            {"slot": slot_label(s),
             "dates": [f"{d:%d/%m}" + (" (đã qua)" if k == "past" else "") for d, k in occ[s]]}
            for s in slots
        ],
        "results": [
            {
                "id": r["teacher"]["id"], "name": r["teacher"]["name"],
                "gender": r["teacher"]["gender"], "nat": r["teacher"]["nationality"],
                "region": r["teacher"].get("region", ""), "score": r["teacher"]["score"],
                "pref": r["teacher"]["preferred"], "n": len(r["covered"]),
                "past": f"{r['pok']}/{r['pn']}", "fut": f"{r['fok']}/{r['fn']}",
                "warn": r["warn"],
                "slots": [r["per"][s] for s in slots if s in r["per"]],
            }
            for r in res[:80]
        ],
        "plan": [
            {"id": r["teacher"]["id"], "name": r["teacher"]["name"],
             "slots": [slot_label(s) for s in sorted(r["covered"])]}
            for r in plan
        ],
        "missing": [slot_label(s) for s in sorted(rem)],
    }


def start_finder_job(p):
    jid = uuid.uuid4().hex[:8]
    FINDER_GCACHE.clear()  # quét mới từ Mock Server để thấy tốc độ & biểu đồ RPS thật
    job = FINDER_JOBS[jid] = {
        "id": jid, "stage": "Khởi tạo...", "done": 0, "total": 0,
        "result": None, "error": None, "t0": time.time(),
    }

    def _work():
        try:
            job["result"] = run_finder_job(job, p)
        except Exception as e:
            job["error"] = str(e)

    threading.Thread(target=_work, daemon=True).start()
    return jid


# =====================================================================================
#  TOOL 3: HISTORY-FIRST RADAR + JSON RADAR + AUTO-ASSIGN (từ rate_v57_ultra.py)
# =====================================================================================
STUDENT_CANCEL_PHRASES = ["HỦY DO HỌC VIÊN", "HỌC VIÊN HỦY", "HV HỦY", "STUDENT CANCEL"]
NON_STUDENT_CANCEL_PHRASES = [
    "HỦY DO GIÁO VIÊN", "GIÁO VIÊN HỦY", "GV HỦY", "HỦY DO NHÂN VIÊN",
    "OPS HỦY", "HỦY DO HỆ THỐNG", "NO COMPENSATION", "FREE CANCELLATION",
]
ZERO_COMP_RE = re.compile(r"(?<!\d)0%\s*COMPENSATION", re.I)


def classify_cancel_rule(status_text, note, income, revenue):
    """Quy tắc nghiệp vụ Sạch Lịch Sử (Revenue vs Income)."""
    txt = norm_cancel(f"{status_text} {note}")
    if ZERO_COMP_RE.search(txt):
        return "BLOCKED", "0% COMPENSATION — không bù rate"
    for bad in NON_STUDENT_CANCEL_PHRASES:
        if bad in txt:
            return "BLOCKED", f"{bad} — không phải học viên hủy"

    rev = int(revenue or 0)
    inc = int(income or 0)
    money_tag = f"Inc:{inc:,} | Rev:{rev:,}"
    if rev > 0:
        tag = "50% Comp" if inc == 0 else "100% Comp"
        return "STUDENT", f"HV HỦY ({tag} · {money_tag})"
    if inc > 0:
        return "BLOCKED", f"OPS HỦY ({money_tag})"
    return "PENDING_MONEY", f"CHƯA CÓ REVENUE ({money_tag})"


class RadarEngine:
    """Chạy thật các luồng History Radar, JSON Radar, Verify & Post-Assign trên Mock Server."""

    def __init__(self):
        self.lock = threading.RLock()
        self.running = False
        self.auto_sim = False
        self.stop_ev = threading.Event()
        self.logs = deque(maxlen=150)
        self.bookings = {}         # bid -> dict state
        self.verified_cancel = {}  # (tid, start, end) -> (verdict, detail)
        self.handled_cancels = set()
        self.banned_teachers = {}  # tid -> until_ts
        self.known_slot_tids = {}  # slot_key -> set(tid)
        self.stats = self._empty_stats()
        self.threads = []

    def _empty_stats(self):
        return {
            "hist_polls": 0, "json_polls": 0, "hist_triggers": 0, "json_triggers": 0,
            "verified_student": 0, "blocked_ops": 0, "blocked_other": 0,
            "assign_try": 0, "assign_ok": 0, "race_lost": 0, "ops_removed": 0,
            "stable_done": 0, "avg_hist_ms": 0.0, "avg_json_ms": 0.0,
        }

    def log(self, level, msg):
        entry = {"time": datetime.now().strftime("%H:%M:%S.%f")[:11], "level": level, "msg": msg}
        with self.lock:
            self.logs.appendleft(entry)

    def _http_get(self, path, params=None):
        url = SERVER_BASE_URL + path + (("?" + urlencode(params)) if params else "")
        t0 = time.perf_counter()
        with urlopen(Request(url, headers={"Accept": "application/json", "X-Caller": "Tool-2 Radar"}), timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        return data, (time.perf_counter() - t0) * 1000.0

    def _http_post(self, path, payload):
        url = SERVER_BASE_URL + path
        body = json.dumps(payload).encode("utf-8")
        t0 = time.perf_counter()
        with urlopen(Request(url, data=body, headers={"Content-Type": "application/json", "X-Caller": "Tool-2 Radar"}, method="POST"), timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        return data, (time.perf_counter() - t0) * 1000.0

    def sync_bookings_from_mock(self):
        """Nạp booking từ Mock Server (giống nạp nóng ids.txt)."""
        with MOCK.lock:
            all_ids = list(MOCK.radar_bookings.keys())
        new_ids = []
        with self.lock:
            for bid in all_ids:
                if bid not in self.bookings:
                    self.bookings[bid] = {
                        "id": bid, "state": "WATCHING", "start": "", "end": "", "mins": 0,
                        "program": "", "student_code": "", "csrf": "", "rec_num": "1",
                        "teacher_id": "0", "teacher_name": "", "assigned_at": 0.0,
                        "stable_since": 0.0, "last_note": "Đang nạp form...",
                    }
                    new_ids.append(bid)
        for bid in new_ids:
            self._warmup_one(bid)

    def _warmup_one(self, bid):
        try:
            info, _ = self._http_get("/mock/booking/list", {"booking_id": bid})
            items = info.get("items") or []
            if not items:
                return
            it = items[0]
            form, _ = self._http_get("/mock/booking/update-teacher-form", {"id": bid})
            with self.lock:
                b = self.bookings.get(bid)
                if not b:
                    return
                b["start"] = it["start"]
                b["end"] = it["end"]
                b["mins"] = it["mins"]
                b["program"] = it["program"]
                b["student_code"] = it["student_code"]
                b["csrf"] = form.get("csrf", "")
                b["rec_num"] = form.get("record_number", "1")
                b["teacher_id"] = form.get("current_teacher_id", "0")
                if b["teacher_id"] != "0":
                    b["state"] = "HANDLED"
                    b["last_note"] = "Đã có GV từ trước"
                else:
                    b["last_note"] = f"Form nóng sẵn sàng (CSRF {b['csrf'][:6]}…)"
            self.log("info", f"🕒 [BK #{bid}] Nạp giờ {it['start'][11:]}–{it['end'][11:]} ({it['mins']}m) & form CSRF nóng.")
        except Exception as e:
            self.log("warn", f"⚠️ [BK #{bid}] Lỗi warmup: {e}")

    def start(self, auto_sim=False):
        with self.lock:
            if self.running:
                self.auto_sim = bool(auto_sim)
                return
            self.running = True
            self.auto_sim = bool(auto_sim)
            self.stop_ev.clear()
            self.logs.clear()
            self.bookings.clear()
            self.verified_cancel.clear()
            self.handled_cancels.clear()
            self.banned_teachers.clear()
            self.known_slot_tids.clear()
            self.stats = self._empty_stats()

        self.log("info", "🚀 Khởi động HISTORY-FIRST RADAR (History Radar + JSON Radar song song trên Mock Server).")
        self.sync_bookings_from_mock()

        # Seed các ca hủy có sẵn để không bắn nhầm ca cũ
        try:
            data, _ = self._http_get("/mock/booking/list", {"status": "7"})
            for r in data.get("items") or []:
                v, det = classify_cancel_rule(r["status_text"], r["note"], r["income"], r["revenue"])
                with self.lock:
                    self.handled_cancels.add((r["bid"], r["teacher_id"]))
                    self.verified_cancel[(r["teacher_id"], r["start"], r["end"])] = (v, f"#{r['bid']} {det}")
            self.log("info", f"🧠 Nạp RAM Cache ban đầu xong ({len(data.get('items') or [])} ca hủy lịch sử).")
        except Exception:
            pass

        for target in (self._history_loop, self._json_loop, self._monitor_loop, self._autosim_loop):
            th = threading.Thread(target=target, daemon=True)
            th.start()
            self.threads.append(th)

    def stop(self):
        with self.lock:
            if not self.running:
                return
            self.running = False
            self.auto_sim = False
            self.stop_ev.set()
        self.log("warn", "🛑 Đã dừng Radar.")

    def set_auto_sim(self, enabled):
        with self.lock:
            self.auto_sim = bool(enabled)
        self.log("info", f"🎬 Chế độ tự sinh sự kiện mô phỏng: {'BẬT' if enabled else 'TẮT'}.")

    def _is_banned(self, tid):
        until = self.banned_teachers.get(str(tid))
        if not until:
            return False
        if time.time() > until:
            self.banned_teachers.pop(str(tid), None)
            return False
        return True

    def _attempt_assign(self, source_tag, tid, tname, start_iso, end_iso, mins, verify_det):
        if self._is_banned(tid):
            self.log("warn", f"⛔ [{source_tag}] Bỏ qua {tname} (#{tid}) vì đang trong thời gian cấm tạm (Ops vừa gỡ).")
            return
        with self.lock:
            cands = [
                b for b in self.bookings.values()
                if b["state"] == "WATCHING" and b["start"] == start_iso and b["end"] == end_iso and b["mins"] == mins
            ]
        if not cands:
            return

        b = cands[0]
        with self.lock:
            self.stats["assign_try"] += 1
        self.log("trigger", f"⚡ [{source_tag}] Phát hiện {tname} (#{tid}) ✅ {verify_det} → bắn POST gán vào BK #{b['id']}!")

        try:
            res, ms = self._http_post("/mock/booking/assign-teacher", {
                "booking_id": b["id"],
                "teacher_id": str(tid),
                "csrf": b["csrf"],
                "record_number": b["rec_num"],
            })
            if res.get("success"):
                with self.lock:
                    b["state"] = "ASSIGNED"
                    b["teacher_id"] = str(tid)
                    b["teacher_name"] = tname
                    b["assigned_at"] = time.time()
                    b["stable_since"] = 0.0
                    b["last_note"] = f"Đã gán ({source_tag}, POST {ms:.0f}ms) · đang chờ xác nhận ổn định"
                    self.stats["assign_ok"] += 1
                self.log("ok", f"🎉 [BK #{b['id']}] GÁN THÀNH CÔNG → {tname} (#{tid}) | POST {ms:.0f}ms ({source_tag})")
            else:
                msg = res.get("message", "lỗi không rõ")
                low = msg.lower()
                if "bận" in low or "process khác" in low:
                    with self.lock:
                        self.stats["race_lost"] += 1
                        b["last_note"] = f"Thua đua {tname} ({ms:.0f}ms)"
                    self.log("warn", f"❌ [BK #{b['id']}] Thua đua {tname} (POST {ms:.0f}ms): {msg}")
                elif "csrf" in low:
                    self._warmup_one(b["id"])
                else:
                    self.log("warn", f"❌ [BK #{b['id']}] Bị từ chối ({ms:.0f}ms): {msg}")
        except HTTPError as e:
            self.log("err", f"🚧 [BK #{b['id']}] POST gặp HTTP {e.code} (Server đang quá tải).")
        except Exception as e:
            self.log("err", f"⚠️ [BK #{b['id']}] Lỗi POST: {e}")

    def _history_loop(self):
        ms_sum = 0.0
        while not self.stop_ev.is_set():
            try:
                data, ms = self._http_get("/mock/booking/list", {"status": "7"})
                with self.lock:
                    self.stats["hist_polls"] += 1
                    ms_sum += ms
                    self.stats["avg_hist_ms"] = round(ms_sum / self.stats["hist_polls"], 1)
                for r in data.get("items") or []:
                    ev_key = (r["bid"], r["teacher_id"])
                    verdict, det = classify_cancel_rule(r["status_text"], r["note"], r["income"], r["revenue"])
                    with self.lock:
                        self.verified_cancel[(r["teacher_id"], r["start"], r["end"])] = (verdict, f"#{r['bid']} {det}")
                        if ev_key in self.handled_cancels:
                            continue
                        self.handled_cancels.add(ev_key)
                    if verdict == "STUDENT":
                        with self.lock:
                            self.stats["verified_student"] += 1
                            self.stats["hist_triggers"] += 1
                        self._attempt_assign(
                            "HIST-RADAR +0ms", r["teacher_id"], r["teacher_name"],
                            r["start"], r["end"], r["mins"], f"ca hủy #{r['bid']} {det}",
                        )
                    else:
                        with self.lock:
                            if "OPS HỦY" in det:
                                self.stats["blocked_ops"] += 1
                            else:
                                self.stats["blocked_other"] += 1
                        self.log("block", f"🛡️ [SẠCH LỊCH SỬ] CHẶN {r['teacher_name']} (#{r['teacher_id']}) ca hủy #{r['bid']} → {det}")
            except HTTPError as e:
                if e.code == 429:
                    self.log("warn", "🚧 History Radar gặp HTTP 429 → tự giảm nhịp chờ 2.5s...")
                    self.stop_ev.wait(2.5)
                    continue
            except Exception:
                pass
            self.stop_ev.wait(0.45)

    def _json_loop(self):
        ms_sum = 0.0
        while not self.stop_ev.is_set():
            with self.lock:
                groups = {}
                for b in self.bookings.values():
                    if b["state"] == "WATCHING" and b["start"]:
                        sk = (b["start"], b["end"], b["mins"])
                        groups.setdefault(sk, b["id"])
            for sk, rep_id in groups.items():
                if self.stop_ev.is_set():
                    break
                try:
                    data, ms = self._http_get("/mock/booking/get-teacher-follow-schedule", {"id": rep_id})
                    with self.lock:
                        self.stats["json_polls"] += 1
                        ms_sum += ms
                        self.stats["avg_json_ms"] = round(ms_sum / self.stats["json_polls"], 1)
                    prev = self.known_slot_tids.setdefault(sk, set())
                    cur = set()
                    for item in data.get("results") or []:
                        tid = str(item["id"])
                        txt = item["text"]
                        up = norm_upper(txt)
                        if not any(k in up for k in TARGET_KEYWORDS):
                            continue
                        if any(k in up for k in BANNED_KEYWORDS):
                            continue
                        if not SURNAME_RE.search(up):
                            continue
                        cur.add(tid)
                        if tid not in prev:
                            # Kiểm tra RAM cache xác minh học viên hủy
                            v = self.verified_cancel.get((tid, sk[0], sk[1]))
                            if v and v[0] == "STUDENT":
                                with self.lock:
                                    self.stats["json_triggers"] += 1
                                name = txt.split(" - ")[0].strip()
                                self._attempt_assign("JSON-RADAR", tid, name, sk[0], sk[1], sk[2], v[1])
                    self.known_slot_tids[sk] = cur
                except HTTPError as e:
                    if e.code == 429:
                        self.stop_ev.wait(2.0)
                        break
                except Exception:
                    pass
                self.stop_ev.wait(0.28)
            if not groups:
                self.stop_ev.wait(0.6)

    def _monitor_loop(self):
        """Giám sát sau khi gán (phát hiện Ops gỡ GV hoặc chốt hoàn tất sau 15s ổn định) + nạp nóng booking mới."""
        while not self.stop_ev.is_set():
            self.sync_bookings_from_mock()
            with self.lock:
                assigned = [b for b in self.bookings.values() if b["state"] == "ASSIGNED"]
            for b in assigned:
                if self.stop_ev.is_set():
                    break
                now = time.time()
                if now - b["assigned_at"] < 3.0:
                    continue
                try:
                    form, _ = self._http_get("/mock/booking/update-teacher-form", {"id": b["id"]})
                    cur_tid = str(form.get("current_teacher_id", "0"))
                    with self.lock:
                        b["csrf"] = form.get("csrf", b["csrf"])
                        b["rec_num"] = form.get("record_number", b["rec_num"])
                        if cur_tid == b["teacher_id"]:
                            if not b["stable_since"]:
                                b["stable_since"] = now
                                b["last_note"] = f"Hệ thống đã ghi nhận GV {b['teacher_name']}"
                                self.log("info", f"🔒 [BK #{b['id']}] Xác nhận hệ thống đang giữ GV {b['teacher_name']}.")
                            elif now - b["stable_since"] >= 14.0:
                                b["state"] = "DONE"
                                b["last_note"] = f"HOÀN TẤT — GV {b['teacher_name']} ổn định"
                                self.stats["stable_done"] += 1
                                self.log("ok", f"✅ [BK #{b['id']}] HOÀN TẤT! GV {b['teacher_name']} đã ổn định, ngừng theo dõi.")
                        else:
                            old_tid, old_name = b["teacher_id"], b["teacher_name"]
                            self.stats["ops_removed"] += 1
                            self.banned_teachers[old_tid] = now + 45.0
                            b["state"] = "WATCHING"
                            b["teacher_id"] = "0"
                            b["teacher_name"] = ""
                            b["stable_since"] = 0.0
                            b["last_note"] = f"Ops vừa gỡ {old_name} → đã cấm tạm GV & quét lại"
                            self.log("err", f"😡 [BK #{b['id']}] Ops đã GỠ GV {old_name} (#{old_tid})! Cấm tạm GV 45s & đưa booking quay lại WATCHING.")
                except Exception:
                    pass
            self.stop_ev.wait(2.0)

    def _autosim_loop(self):
        """Khi bật Auto-Sim, cứ mỗi 3.5 giây tự bắn 1 sự kiện ngẫu nhiên để quay video liên tục."""
        bag = ["student_100", "ops_fake", "student_50", "teacher_cancel", "race_loss", "student_100", "zero_comp"]
        while not self.stop_ev.is_set():
            if self.auto_sim:
                with self.lock:
                    has_open = any(b["state"] == "WATCHING" for b in self.bookings.values())
                    has_assigned = any(b["state"] == "ASSIGNED" for b in self.bookings.values())
                if not has_open:
                    MOCK.inject_scenario("add_booking")
                elif has_assigned and random.random() < 0.16:
                    MOCK.inject_scenario("ops_remove")
                else:
                    MOCK.inject_scenario(random.choice(bag))
            self.stop_ev.wait(3.5)

    def get_state(self):
        with self.lock:
            bks = sorted(self.bookings.values(), key=lambda x: (x["state"] != "WATCHING", x["start"], x["id"]))
            st = dict(self.stats)
            logs = list(self.logs)[:60]
            banned = [
                {"tid": k, "rem": max(0, int(v - time.time()))}
                for k, v in self.banned_teachers.items() if v > time.time()
            ]
        with MOCK.lock:
            cancels = []
            for r in MOCK.cancelled_feed[:16]:
                v, det = classify_cancel_rule(r["status_text"], r["note"], r["income"], r["revenue"])
                cancels.append({
                    "bid": r["bid"], "created_at": r["created_at"],
                    "slot": f"{r['start']:%H:%M}–{r['end']:%H:%M} ({r['mins']}m)",
                    "teacher_id": r["teacher_id"], "teacher_name": r["teacher_name"],
                    "status_text": r["status_text"], "note": r["note"],
                    "income": r["income"], "revenue": r["revenue"],
                    "verdict": v, "detail": det,
                })
        return {
            "running": self.running,
            "auto_sim": self.auto_sim,
            "stats": st,
            "bookings": bks,
            "logs": logs,
            "cancels": cancels,
            "banned": banned,
        }


RADAR = RadarEngine()


# =====================================================================================
#  GIAO DIỆN WEB TƯƠNG TÁC (SINGLE-FILE PORTFOLIO STUDIO)
# =====================================================================================
HTML_PAGE = r"""<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ops Automation Studio — Portfolio Interactive Demo</title>
<style>
  * { box-sizing: border-box; }
  body { margin:0; font-family: -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
         background:#f4f6fa; color:#1b2430; -webkit-font-smoothing:antialiased; font-size:13.5px; }
  header { background:linear-gradient(135deg,#172554 0%,#1d4ed8 55%,#2563eb 100%); color:#fff; padding:26px 28px 22px; }
  header .top { max-width:1360px; margin:0 auto; display:flex; justify-content:space-between; align-items:flex-start; gap:16px; flex-wrap:wrap; }
  header h1 { margin:0 0 6px; font-size:22px; letter-spacing:-.3px; }
  header p { margin:0; opacity:.88; font-size:13px; }
  .badge-row { margin-top:12px; display:flex; gap:8px; flex-wrap:wrap; }
  .badge { background:rgba(255,255,255,.15); border:1px solid rgba(255,255,255,.25); padding:3px 10px; border-radius:100px; font-size:11.5px; }
  .hdr-actions { display:flex; gap:8px; align-items:center; flex-wrap:wrap; }
  .wrap { max-width:1360px; margin:0 auto; padding:18px 20px 56px; }
  .tabs { display:flex; gap:8px; margin-bottom:18px; flex-wrap:wrap; }
  .tab { padding:10px 18px; border-radius:10px; background:#fff; border:1px solid #dde3ec;
         cursor:pointer; font-size:13.5px; font-weight:600; color:#475569; transition:.15s; }
  .tab:hover { border-color:#94a3b8; }
  .tab.active { background:#0f172a; color:#fff; border-color:#0f172a; }
  .panel { display:none; }
  .panel.active { display:block; animation:fade .2s ease; }
  @keyframes fade { from{opacity:0;transform:translateY(4px)} to{opacity:1;transform:none} }

  .grid-finder { display:grid; grid-template-columns:380px 1fr; gap:16px; align-items:start; }
  .grid-radar { display:grid; grid-template-columns:1.15fr 1fr; gap:16px; align-items:start; }
  @media (max-width:1020px) { .grid-finder, .grid-radar { grid-template-columns:1fr; } }

  .card { background:#fff; border:1px solid #e4eaf2; border-radius:12px; padding:16px 18px; margin-bottom:16px; box-shadow:0 1px 2px rgba(15,23,42,.03); }
  .card h2 { margin:0 0 4px; font-size:15.5px; color:#0f172a; }
  .card .sub { color:#64748b; font-size:12px; margin-bottom:12px; }

  .kpis { display:grid; grid-template-columns:repeat(auto-fit,minmax(150px,1fr)); gap:12px; margin-bottom:16px; }
  .kpi { background:#fff; border:1px solid #e4eaf2; border-radius:11px; padding:13px 15px; }
  .kpi .v { font-size:23px; font-weight:700; color:#0f172a; letter-spacing:-.5px; }
  .kpi .l { font-size:11.5px; color:#64748b; margin-top:2px; }

  label { display:block; font-size:12px; color:#475569; font-weight:600; margin:9px 0 3px; }
  input, select { width:100%; padding:7px 9px; border:1px solid #cbd5e1; border-radius:6px; font-size:13px; background:#fff; }
  .row2 { display:grid; grid-template-columns:1fr 1fr; gap:8px; }
  .day-row { display:flex; align-items:center; gap:8px; margin:4px 0; }
  .day-row input[type=checkbox] { width:auto; }
  .day-row span { width:28px; font-weight:600; }
  .day-row select { width:92px; padding:4px 6px; }
  .nats { display:flex; gap:12px; flex-wrap:wrap; padding:6px 8px; border:1px solid #cbd5e1; border-radius:6px; background:#f8fafc; }
  .nats label { display:flex; align-items:center; gap:5px; margin:0; font-weight:500; color:#1e293b; cursor:pointer; }
  .nats input { width:auto; }

  .btn { display:inline-flex; align-items:center; justify-content:center; gap:6px; padding:8px 14px; border-radius:8px;
         border:0; font-weight:600; font-size:13px; cursor:pointer; transition:.15s; }
  .btn:disabled { opacity:.55; cursor:not-allowed; }
  .btn-primary { background:#2563eb; color:#fff; }
  .btn-primary:hover:not(:disabled) { background:#1d4ed8; }
  .btn-green { background:#059669; color:#fff; }
  .btn-green:hover:not(:disabled) { background:#047857; }
  .btn-red { background:#dc2626; color:#fff; }
  .btn-red:hover:not(:disabled) { background:#b91c1c; }
  .btn-amber { background:#d97706; color:#fff; }
  .btn-amber:hover:not(:disabled) { background:#b45309; }
  .btn-ghost { background:#fff; color:#1e293b; border:1px solid #cbd5e1; }
  .btn-ghost:hover:not(:disabled) { background:#f1f5f9; }
  .btn-sm { padding:5px 10px; font-size:12px; border-radius:6px; }
  .btn-block { width:100%; margin-top:10px; padding:10px; }

  table { width:100%; border-collapse:collapse; font-size:12.5px; }
  th { text-align:left; font-size:11px; text-transform:uppercase; letter-spacing:.35px; color:#64748b;
       padding:7px 8px; border-bottom:1px solid #e2e8f0; background:#f8fafc; }
  td { padding:8px; border-bottom:1px solid #f1f5f9; vertical-align:top; }
  .pill { display:inline-block; padding:2px 8px; border-radius:100px; font-size:11px; font-weight:600; }
  .pill.good { background:#dcfce7; color:#15803d; }
  .pill.bad { background:#fee2e2; color:#b91c1c; }
  .pill.warn { background:#fef3c7; color:#b45309; }
  .pill.blue { background:#dbeafe; color:#1d4ed8; }
  .pill.gray { background:#e2e8f0; color:#475569; }

  .bar { height:10px; background:#e2e8f0; border-radius:100px; overflow:hidden; margin:8px 0; }
  .bar > i { display:block; height:100%; background:#2563eb; width:0; transition:width .25s; }
  .ok { color:#15803d; } .red { color:#b91c1c; } .no { color:#64748b; }
  .w-system { color:#15803d; } .w-ops { color:#b45309; } .w-unknown { color:#b91c1c; }

  .console { background:#0b1220; color:#e2e8f0; font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;
             font-size:12px; line-height:1.55; padding:12px; border-radius:10px; height:360px; overflow-y:auto; }
  .log-line { margin-bottom:4px; border-bottom:1px solid rgba(255,255,255,.04); padding-bottom:3px; }
  .log-time { color:#64748b; margin-right:6px; }
  .lv-ok { color:#4ade80; } .lv-trigger { color:#38bdf8; } .lv-block { color:#fbbf24; }
  .lv-warn { color:#fb923c; } .lv-err { color:#f87171; } .lv-info { color:#cbd5e1; }

  .scenario-bar { display:flex; flex-wrap:wrap; gap:7px; margin-top:8px; }
  .chart { display:flex; align-items:flex-end; gap:3px; height:160px; padding:6px 2px 0; border-bottom:1px solid #cbd5e1; }
  .chart .col { flex:1; display:flex; flex-direction:column; justify-content:flex-end; height:100%; }
  .chart .seg-ok { background:#2563eb; border-radius:2px 2px 0 0; }
  .chart .seg-429 { background:#ef4444; border-radius:2px 2px 0 0; }
  .small { font-size:12px; color:#64748b; }
  .modal-bg { position:fixed; inset:0; background:rgba(15,23,42,.5); display:none; align-items:center; justify-content:center; z-index:99; padding:16px; }
  .modal { background:#fff; border-radius:12px; padding:18px 20px; max-width:560px; width:100%; box-shadow:0 20px 50px rgba(0,0,0,.25); }
  body.embed header { padding:12px 16px; }
  body.embed header h1 { font-size:16px; margin-bottom:2px; }
  body.embed header p, body.embed .badge-row, body.embed #btn_split_link, body.embed #btn_company_link { display:none; }
  body.embed .wrap { padding:12px 14px 30px; }
</style>
</head>
<body>
<header>
  <div class="top">
    <div>
      <h1>Ops Automation Studio — Interactive Portfolio Demo</h1>
      <p>Chạy thật cả 3 công cụ vận hành trên Local Mock Dashboard · Dữ liệu giả lập 100% · Không cookie, không API công ty</p>
      <div class="badge-row">
        <span class="badge">Python Standard Library</span>
        <span class="badge">Live HTTP Mock Server</span>
        <span class="badge">Adaptive Throttling (429)</span>
        <span class="badge">History-First Radar</span>
      </div>
    </div>
    <div class="hdr-actions">
      <a class="btn btn-green btn-sm" id="btn_split_link" href="/split" target="_top" style="text-decoration:none">◫ Split-Screen 50/50</a>
      <a class="btn btn-ghost btn-sm" id="btn_company_link" href="/company-dashboard" target="_blank" style="text-decoration:none">🏢 Company Dashboard</a>
      <button class="btn btn-amber btn-sm" onclick="trigger429()">⚡ Giả lập 429 (8s)</button>
      <button class="btn btn-ghost btn-sm" onclick="resetWorld()">↻ Tạo dữ liệu mới</button>
    </div>
  </div>
</header>

<div class="wrap">
  <div class="tabs">
    <div class="tab active" data-p="p1">1 · Tìm Giáo Viên Cố Định</div>
    <div class="tab" data-p="p2">2 · Radar Săn Ca Bù Rate (Live)</div>
    <div class="tab" data-p="p3">3 · Mock Dashboard &amp; Điều Tốc</div>
  </div>

  <!-- ================= TAB 1: FIXED TEACHER FINDER ================= -->
  <div class="panel active" id="p1">
    <div class="grid-finder">
      <div class="card">
        <h2>Bộ lọc yêu cầu học viên</h2>
        <div class="sub">Gửi HTTP request thật tới Mock Server tích hợp, hỗ trợ đa luồng &amp; điều tốc thích ứng.</div>
        <label>Chương trình học</label>
        <select id="f_prog" onchange="updateProgNote()"></select>
        <div class="small" id="f_prognote" style="margin-top:3px"></div>

        <label>Ngày bắt đầu học</label>
        <input id="f_start" type="date" onchange="updateSlotPreview()">

        <label>Khung giờ học (tick ngày &amp; chọn giờ)</label>
        <div id="f_days"></div>
        <div class="small" id="f_preview" style="margin-top:4px;line-height:1.45"></div>

        <div class="row2">
          <div>
            <label>Khu vực (GV VN)</label>
            <select id="f_region"><option value="">Tất cả</option><option>Miền Bắc</option><option>Miền Trung</option><option>Miền Nam</option></select>
          </div>
          <div>
            <label>Giới tính GV</label>
            <select id="f_gender"><option value="">Không yêu cầu</option><option value="nam">Nam</option><option value="nữ">Nữ</option></select>
          </div>
        </div>

        <label>Quốc tịch GV (không tick = tất cả)</label>
        <div class="nats">
          <label><input type="checkbox" class="f_nat" value="Vietnamese"> Vietnamese</label>
          <label><input type="checkbox" class="f_nat" value="Philippines"> Philippines</label>
          <label><input type="checkbox" class="f_nat" value="Indonesia"> Indonesia</label>
        </div>

        <div class="row2">
          <div><label>Điểm tối thiểu</label><input id="f_minscore" type="number" value="75"></div>
          <div><label>Dừng khi đủ (0=hết)</label><input id="f_target" type="number" value="12" min="0"></div>
        </div>

        <div class="row2">
          <div><label>Loại trừ (Teacher ID)</label><input id="f_exclude" placeholder="vd: 1005, 1012"></div>
          <div><label>GV ưu tiên (học tiếp)</label><input id="f_prefer" placeholder="vd: 1001"></div>
        </div>

        <div class="row2">
          <div>
            <label>Xem quá khứ</label>
            <select id="f_back" onchange="updateSlotPreview()"><option value="0">Không</option><option value="1">1 tuần</option><option value="2" selected>2 tuần</option><option value="3">3 tuần</option></select>
          </div>
          <div>
            <label>Xem tương lai</label>
            <select id="f_fwd" onchange="updateSlotPreview()"><option value="1">1 tuần</option><option value="2" selected>2 tuần</option><option value="3">3 tuần</option></select>
          </div>
        </div>

        <div class="row2">
          <div>
            <label>Đã dạy quá khứ tối thiểu</label>
            <select id="f_proof"><option value="0">Không yêu cầu</option><option value="1" selected>1 tuần</option><option value="2">2 tuần</option></select>
          </div>
          <div>
            <label>Phủ tối thiểu tương lai</label>
            <select id="f_cov"><option value="0.5" selected>1/2 số tuần tới</option><option value="1">Mọi tuần tới</option></select>
          </div>
        </div>

        <div class="row2">
          <div>
            <label>Cùng 1 GV mọi khung</label>
            <select id="f_strict"><option value="1" selected>Có (nhanh hơn)</option><option value="0">Không (ghép ≤3 GV)</option></select>
          </div>
          <div>
            <label>Tốc độ trần (điều tốc)</label>
            <select id="f_rate"><option value="4">Chậm · 4 req/s</option><option value="8" selected>Vừa · 8 req/s</option><option value="16">Nhanh · 16 req/s</option></select>
          </div>
        </div>

        <button id="f_go" class="btn btn-green btn-block" onclick="runFinder()">▶ Bắt đầu tìm giáo viên</button>
        <button id="f_stop" class="btn btn-red btn-block" style="display:none" onclick="stopFinder()">■ Dừng quét</button>
      </div>

      <div>
        <div class="card" id="f_out">
          <h2>Kết quả quét giáo viên cố định</h2>
          <div class="sub">Đã tick sẵn khung giờ mẫu (T2 19:00 &amp; T5 19:00). Bấm "Bắt đầu tìm giáo viên" để chạy thử — bạn có thể bấm "Giả lập Server 429" ở góc trên trong lúc đang quét để xem bộ điều tốc tự xử lý!</div>
          <div class="small">Mỗi dòng kết quả có thể bấm mở chi tiết từng tuần quá khứ/tương lai, xem cảnh báo <b>Hide (Hệ thống vs Ops)</b> và xuất file CSV.</div>
        </div>
        <div class="card" id="f_ctrl_card" style="display:none">
          <h2>Nhật ký điều tốc thích ứng (Adaptive Controller)</h2>
          <div id="f_ctrl_log" class="small" style="line-height:1.6"></div>
        </div>
      </div>
    </div>
  </div>

  <!-- ================= TAB 2: HISTORY-FIRST RADAR ================= -->
  <div class="panel" id="p2">
    <div class="card">
      <div style="display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap">
        <div>
          <h2>Radar Săn Ca Bù Rate (History-First + JSON Radar song song)</h2>
          <div class="sub" style="margin-bottom:0">Bật Radar rồi bấm các nút kịch bản bên dưới (hoặc bật Auto-Sim) để xem tool phân loại Revenue/Income và bắn POST gán thẳng trong thời gian thực.</div>
        </div>
        <div style="display:flex;gap:8px;flex-wrap:wrap">
          <button id="r_start" class="btn btn-green" onclick="radarStart(false)">▶ Bật Radar</button>
          <button id="r_auto" class="btn btn-primary" onclick="radarToggleAuto()">🎬 Auto-Sim: TẮT</button>
          <button id="r_stop" class="btn btn-red" onclick="radarStop()" disabled>■ Dừng Radar</button>
        </div>
      </div>
      <div class="scenario-bar">
        <span class="small" style="align-self:center;font-weight:600;margin-right:4px">Bắn sự kiện mô phỏng:</span>
        <button class="btn btn-ghost btn-sm" onclick="inject('student_100')">✅ HV hủy (100% Comp · Rev&gt;0)</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('student_50')">✅ HV hủy (50% Comp · Rev&gt;0, Inc=0)</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('ops_fake')">🛡️ Ops hủy giả dạng "HV hủy" (Rev=0, Inc&gt;0)</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('teacher_cancel')">🛡️ GV hủy / No Comp</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('zero_comp')">🛡️ 0% Compensation</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('race_loss')">⚡ Đua tốc độ (GV bị tranh)</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('ops_remove')">😡 Ops gỡ GV vừa gán</button>
        <button class="btn btn-ghost btn-sm" onclick="inject('add_booking')">➕ Thêm Booking mới</button>
      </div>
    </div>

    <div class="kpis" id="r_kpis"></div>

    <div class="grid-radar">
      <div>
        <div class="card">
          <h2>Danh sách Booking đang theo dõi</h2>
          <div class="sub">Gom theo khung giờ &amp; thời lượng, tự giữ form CSRF nóng và giám sát ổn định sau gán.</div>
          <div style="overflow-x:auto">
            <table><thead><tr><th>Booking</th><th>Khung giờ</th><th>Trạng thái</th><th>GV được gán</th><th>Ghi chú</th></tr></thead>
            <tbody id="r_bookings"></tbody></table>
          </div>
        </div>
        <div class="card">
          <h2>Dòng sự kiện ca hủy (/booking/list · status=7)</h2>
          <div class="sub">Quy tắc nghiệp vụ: <b>Revenue &gt; 0</b> → BẮT · <b>Income &gt; 0 &amp; Revenue = 0</b> → CHẶN (Ops hủy).</div>
          <div style="overflow-x:auto">
            <table><thead><tr><th>Ca hủy</th><th>GV &amp; Giờ</th><th>Trạng thái hiển thị</th><th>Rev / Inc</th><th>Phán quyết</th></tr></thead>
            <tbody id="r_cancels"></tbody></table>
          </div>
        </div>
      </div>

      <div class="card">
        <h2>Live Radar Terminal Log</h2>
        <div class="sub">Luồng log thời gian thực giống hệt phiên bản console chạy thực tế.</div>
        <div class="console" id="r_console">Bấm "▶ Bật Radar" để khởi động History Radar &amp; JSON Radar...</div>
        <div id="r_banned" class="small" style="margin-top:8px"></div>
      </div>
    </div>
  </div>

  <!-- ================= TAB 3: MOCK DASHBOARD & THROTTLE MONITOR ================= -->
  <div class="panel" id="p3">
    <div class="kpis" id="m_kpis"></div>
    <div class="card">
      <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:10px">
        <div>
          <h2>Lưu lượng HTTP tới Local Mock Dashboard (60 giây gần nhất)</h2>
          <div class="sub" style="margin-bottom:0">Cột xanh = HTTP 200 OK · Cột đỏ = HTTP 429 Too Many Requests. Hãy chạy Tab 1 hoặc Tab 2 rồi bấm "Giả lập Server 429" để xem biểu đồ phản ứng thật.</div>
        </div>
        <div style="display:flex;gap:8px;align-items:center">
          <span class="small">Tự chặn 429 khi vượt:</span>
          <select id="m_thresh" style="width:140px" onchange="setAuto429()">
            <option value="0" selected>Tắt (chỉ bấm tay)</option>
            <option value="12">12 req/giây</option>
            <option value="20">20 req/giây</option>
          </select>
        </div>
      </div>
      <div class="chart" id="m_chart"></div>
      <div class="small" style="margin-top:6px" id="m_status"></div>
    </div>

    <div class="grid-radar">
      <div class="card">
        <h2>Nhật ký sự kiện Mock Dashboard</h2>
        <div class="sub">Ghi nhận các thay đổi trạng thái trên server giả lập.</div>
        <div id="m_events" style="max-height:300px;overflow:auto"></div>
      </div>
      <div class="card">
        <h2>Live API Trace (60 request gần nhất vào /mock/)</h2>
        <div class="sub">Chứng minh mọi dữ liệu đều gọi HTTP thật từ Mock Company Dashboard.</div>
        <div style="max-height:300px;overflow:auto">
          <table><thead><tr><th>Giờ</th><th>Nguồn</th><th>Endpoint</th><th>Status</th><th>ms</th></tr></thead>
          <tbody id="m_trace"></tbody></table>
        </div>
      </div>
    </div>
    <div class="card">
      <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px">
        <div>
          <h2>Mẫu dữ liệu Giáo viên giả lập (trong Mock Server)</h2>
          <div class="sub" style="margin-bottom:0">Muốn xem và sửa trực tiếp lịch 7 ngày của từng giáo viên? Mở <a href="/company-dashboard" target="_blank" style="color:#2563eb;font-weight:600">Company Dashboard</a>.</div>
        </div>
      </div>
      <div style="max-height:240px;overflow:auto;margin-top:10px">
        <table><thead><tr><th>ID</th><th>Tên GV</th><th>Quốc tịch / KV</th><th>Giới tính</th><th>Điểm</th></tr></thead>
        <tbody id="m_teachers"></tbody></table>
      </div>
    </div>
  </div>
</div>

<!-- Modal xem hồ sơ ưu tiên của học viên (khi bấm vào cảnh báo Hide) -->
<div class="modal-bg" id="modal_bg" onclick="if(event.target===this)this.style.display='none'">
  <div class="modal">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:10px">
      <h2 style="margin:0;font-size:15.5px" id="modal_title">Hồ sơ thời gian học ưu tiên (Mock)</h2>
      <button class="btn btn-ghost btn-sm" onclick="document.getElementById('modal_bg').style.display='none'">Đóng</button>
    </div>
    <div id="modal_body"></div>
  </div>
</div>

<script>
const $ = id => document.getElementById(id);
const fmt = n => Number(n || 0).toLocaleString('vi-VN');
const D = ["T2", "T3", "T4", "T5", "T6", "T7", "CN"];
let PROGS = [], LAST_JOB_ID = null, FINDER_POLLING = false;

// --- Tabs ---
document.querySelectorAll('.tab').forEach(t => t.onclick = () => {
  document.querySelectorAll('.tab').forEach(x => x.classList.toggle('active', x === t));
  document.querySelectorAll('.panel').forEach(x => x.classList.toggle('active', x.id === t.dataset.p));
});

// --- Init Finder UI ---
async function initFinder(){
  PROGS = await (await fetch('/api/finder/programs')).json();
  $('f_prog').innerHTML = PROGS.map(p => `<option value="${p.id}" ${p.id==='102'?'selected':''}>${p.name}</option>`).join('');
  updateProgNote();
  let h = '';
  D.forEach((n, i) => {
    let opts = '';
    for (let m = 480; m <= 1290; m += 30) {
      const hm = `${String(m/60|0).padStart(2,'0')}:${m%60?'30':'00'}`;
      opts += `<option ${hm==='19:00'?'selected':''}>${hm}</option>`;
    }
    const checked = (i === 0 || i === 3) ? 'checked' : '';
    h += `<div class="day-row"><input type="checkbox" id="fd${i}" ${checked} onchange="updateSlotPreview()"><span>${n}</span><select id="ft${i}" onchange="updateSlotPreview()">${opts}</select></div>`;
  });
  $('f_days').innerHTML = h;
  $('f_start').value = new Date(Date.now() - new Date().getTimezoneOffset() * 6e4).toISOString().slice(0, 10);
  updateSlotPreview();
}

function updateProgNote(){
  const p = PROGS.find(x => x.id === $('f_prog').value);
  $('f_prognote').textContent = p ? `Mỗi buổi học chiếm ${p.shifts} ô 30 phút liên tiếp (${p.mins} phút).` : '';
}

function updateSlotPreview(){
  const st = new Date($('f_start').value + 'T00:00:00'), now = new Date(), base = st > now ? st : now;
  const back = +$('f_back').value, fwd = +$('f_fwd').value;
  const fmtD = d => d.toLocaleDateString('vi-VN', {day:'2-digit', month:'2-digit'});
  const lines = [];
  D.forEach((n, i) => {
    if (!$('fd'+i).checked) return;
    const [h, m] = $('ft'+i).value.split(':').map(Number), ds = [];
    let l = new Date(now); l.setHours(h, m, 0, 0);
    l.setDate(l.getDate() - ((((now.getDay() + 6) % 7) - i) + 7) % 7);
    if (l >= now) l.setDate(l.getDate() - 7);
    for (let k = back - 1; k >= 0; k--) { const d = new Date(l); d.setDate(d.getDate() - 7 * k); ds.push(fmtD(d) + ' (qua)'); }
    let a = new Date(base); a.setHours(h, m, 0, 0);
    a.setDate(a.getDate() + (i - ((a.getDay() + 6) % 7) + 7) % 7);
    if (a < base) a.setDate(a.getDate() + 7);
    for (let k = 0; k < fwd; k++) { const d = new Date(a); d.setDate(d.getDate() + 7 * k); ds.push(fmtD(d)); }
    lines.push(`<b>${n} ${$('ft'+i).value}</b>: ${ds.join(', ')}`);
  });
  $('f_preview').innerHTML = lines.length ? 'Các ngày sẽ quét:<br>' + lines.join('<br>') : '<span class="red">Chưa chọn ngày nào.</span>';
}

async function runFinder(){
  const slots = [];
  D.forEach((n, i) => { if ($('fd'+i).checked) slots.push({d: i, t: $('ft'+i).value}); });
  if (!slots.length) { alert('Hãy chọn ít nhất 1 khung giờ.'); return; }
  const nats = [...document.querySelectorAll('.f_nat:checked')].map(x => x.value);
  const body = {
    program: $('f_prog').value, start: $('f_start').value, slots, nats,
    regions: $('f_region').value ? [$('f_region').value] : [],
    gender: $('f_gender').value, minscore: $('f_minscore').value,
    target: $('f_target').value, exclude: $('f_exclude').value, prefer: $('f_prefer').value,
    back: $('f_back').value, fwd: $('f_fwd').value, proof: $('f_proof').value,
    cov: $('f_cov').value, strict: $('f_strict').value, rate: $('f_rate').value
  };
  $('f_go').disabled = true; $('f_stop').style.display = 'inline-flex';
  $('f_ctrl_card').style.display = 'block';
  $('f_out').innerHTML = `<h2>Đang quét giáo viên...</h2><div id="f_st" class="small">Đang gửi yêu cầu tới Mock Dashboard...</div><div class="bar"><i id="f_pb"></i></div>`;

  const res = await (await fetch('/api/finder/start', {method:'POST', body: JSON.stringify(body)})).json();
  const jid = res.job;
  FINDER_POLLING = true;
  while (FINDER_POLLING) {
    await new Promise(r => setTimeout(r, 400));
    const s = await (await fetch('/api/finder/status?job=' + jid)).json();
    if (s.ctrl_log) $('f_ctrl_log').innerHTML = s.ctrl_log.map(x => `<div>• ${x}</div>`).join('');
    if (s.error) {
      $('f_out').innerHTML = `<h2>Kết quả</h2><div class="pill bad">${s.error}</div>`;
      break;
    }
    if (s.result) { renderFinderResult(s.result); break; }
    const pct = s.total ? Math.round(100 * s.done / s.total) : 8;
    $('f_pb').style.width = pct + '%';
    $('f_st').innerHTML = `<b>${s.stage}</b>` + (s.total ? ` — ${s.done}/${s.total} GV` : '')
      + (s.pause > 0 ? ` · <span class="red"><b>TẠM DỪNG ${s.pause}s</b> do quá tải (${s.note})</span>`
        : ` · tốc độ hiện tại <b>${s.rate} req/s</b> · đã gửi <b>${s.sent}</b> HTTP request` + (s.slow ? ' <span class="pill warn">đã tự hạ tốc</span>' : ''));
  }
  $('f_go').disabled = false; $('f_stop').style.display = 'none';
  FINDER_POLLING = false;
}

async function stopFinder(){
  await fetch('/api/finder/stop', {method:'POST', body:'{}'});
}

function renderFinderResult(r){
  LAST_JOB_ID = r.job_id;
  let html = `<div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-bottom:8px">
    <div><h2 style="margin:0">Kết quả: ${r.program}</h2>
    <div class="small">Đã kiểm tra ${r.checked}/${r.pool} GV (${r.shifts} ô/buổi) trong ${r.elapsed}s · ${r.sent} HTTP request thật tới Mock Server.${r.stopped ? ` Đã dừng sớm khi đủ ${r.stopped} GV.` : ''}</div></div>
    <a class="btn btn-ghost btn-sm" href="/api/finder/csv?job=${r.job_id}" download>⬇ Xuất CSV</a>
  </div>`;
  html += `<div class="small" style="margin-bottom:10px">Ngày đã kiểm tra: ${r.scan.map(x => `<b>${x.slot}</b> (${x.dates.join(', ')})`).join(' · ')}</div>`;

  if (r.plan.length && (!r.results.length || r.results[0].n < r.total)) {
    html += `<div class="card" style="background:#f8fafc;margin-bottom:12px"><b>Phương án ghép GV cố định (Greedy Set-Cover):</b><br>`
      + r.plan.map(p => `• [${p.id}] <b>${p.name}</b> → ${p.slots.join(', ')}`).join('<br>')
      + (r.missing.length ? `<br><span class="red">Chưa có GV cho: ${r.missing.join(', ')}</span>` : '') + `</div>`;
  }

  if (!r.results.length) {
    html += `<p class="small">Không có GV phù hợp. Hãy thử giảm điều kiện "Đã dạy quá khứ" hoặc nới bộ lọc.</p>`;
  } else {
    html += `<div style="overflow-x:auto"><table><thead><tr>
      <th>ID</th><th>Giáo viên (bấm mở chi tiết lịch)</th><th>GT / QT / KV</th><th>Điểm</th><th>Phủ</th><th>Quá khứ</th><th>Tương lai</th>
    </tr></thead><tbody>`;
    r.results.forEach(x => {
      const warns = (x.warn || []).map(w =>
        `<div class="w-${w.src||'unknown'}">⚠ <b>${w.code}</b> (${w.when}) — ${w.txt} <a href="#" onclick="openPriority('${w.uid}','${w.pid}','${w.code}');return false" style="color:#2563eb">[xem hồ sơ]</a></div>`
      ).join('');
      const detail = x.slots.map(k =>
        `<div class="${k.ok?'ok':k.red?'red':'no'}" style="margin-top:4px"><b>${k.ok?'OK':k.red?'ĐỎ':'--'} ${k.l}</b><br><span class="small">${k.cells.join('<br>')}</span></div>`
      ).join('') + (warns ? `<div style="margin-top:6px;padding-top:6px;border-top:1px dashed #e2e8f0">${warns}</div>` : '');
      html += `<tr>
        <td><b>${x.id}</b></td>
        <td><details><summary style="cursor:pointer"><b>${x.name}</b>${x.pref?' <span class="pill blue">ưu tiên</span>':''}${x.warn.length?' <span class="pill warn">có Hide</span>':''}</summary>${detail}</details></td>
        <td>${x.gender} · ${x.nat}${x.region?' · '+x.region:''}</td>
        <td><b>${x.score}</b></td>
        <td><span class="pill ${x.n===r.total?'good':'warn'}">${x.n}/${r.total}</span></td>
        <td>${x.past}</td>
        <td>${x.fut}</td>
      </tr>`;
    });
    html += `</tbody></table></div>`;
  }
  $('f_out').innerHTML = html;
}

async function openPriority(uid, pid, code){
  const rows = await (await fetch(`/mock/api/student-priority?id=${uid}&program_id=${pid}`)).json();
  $('modal_title').textContent = `Hồ sơ ưu tiên của học viên ${code} (Mock Dashboard)`;
  $('modal_body').innerHTML = rows.length
    ? `<table><thead><tr><th>Thứ</th><th>Giờ</th><th>GV cố định (Hide)</th><th>Nguồn cài đặt</th></tr></thead><tbody>`
      + rows.map(r => `<tr><td>${r.days.join(', ')}</td><td>${r.time}</td><td><b>${r.name}</b></td><td><span class="pill ${r.kind==='system'?'good':'warn'}">${r.ops}</span></td></tr>`).join('')
      + `</tbody></table><p class="small" style="margin-top:10px">Quy tắc: <b>Hệ thống</b> tự gán ở trạng thái Hide có thể cân nhắc lấy; <b>Ops</b> chủ động cài thì cần kiểm tra kỹ.</p>`
    : '<p class="small">Không có bản ghi ưu tiên.</p>';
  $('modal_bg').style.display = 'flex';
}

// --- Radar Tab ---
async function radarStart(autoSim){
  await fetch('/api/radar/start', {method:'POST', body: JSON.stringify({auto_sim: autoSim})});
  pollRadar();
}
async function radarStop(){
  await fetch('/api/radar/stop', {method:'POST', body:'{}'});
  pollRadar();
}
async function radarToggleAuto(){
  const cur = $('r_auto').dataset.on === '1';
  if ($('r_start').disabled === false) await radarStart(!cur);
  else await fetch('/api/radar/autosim', {method:'POST', body: JSON.stringify({enabled: !cur})});
  pollRadar();
}
async function inject(scenario){
  const r = await (await fetch('/api/radar/inject', {method:'POST', body: JSON.stringify({scenario})})).json();
  if (!r.ok && r.msg) alert(r.msg);
  pollRadar();
}

async function pollRadar(){
  try {
    const d = await (await fetch('/api/radar/state')).json();
    $('r_start').disabled = d.running;
    $('r_stop').disabled = !d.running;
    $('r_auto').dataset.on = d.auto_sim ? '1' : '0';
    $('r_auto').textContent = d.auto_sim ? '🎬 Auto-Sim: ĐANG CHẠY' : '🎬 Auto-Sim: TẮT';

    const st = d.stats;
    $('r_kpis').innerHTML = [
      {v: d.running ? 'ĐANG QUÉT' : 'ĐÃ DỪNG', l: 'Trạng thái Radar'},
      {v: st.assign_ok, l: 'Gán thẳng thành công'},
      {v: st.blocked_ops, l: 'Ca Ops hủy bị CHẶN'},
      {v: st.hist_polls + ' / ' + st.json_polls, l: 'History / JSON polls'},
      {v: st.avg_hist_ms + ' ms', l: 'Độ trễ TB History Radar'},
      {v: st.ops_removed + ' / ' + st.race_lost, l: 'Ops gỡ / Thua đua'},
    ].map(x => `<div class="kpi"><div class="v">${x.v}</div><div class="l">${x.l}</div></div>`).join('');

    $('r_bookings').innerHTML = d.bookings.map(b => {
      const tone = {WATCHING:'blue', ASSIGNED:'warn', DONE:'good', HANDLED:'gray'}[b.state] || 'gray';
      const slot = b.start ? `${b.start.slice(11)}–${b.end.slice(11)} (${b.mins}m)` : '—';
      return `<tr>
        <td><b>#${b.id}</b><div class="small">${b.student_code}</div></td>
        <td>${slot}<div class="small">${b.program}</div></td>
        <td><span class="pill ${tone}">${b.state}</span></td>
        <td>${b.teacher_name ? `<b>${b.teacher_name}</b> (#${b.teacher_id})` : '<span class="small">chưa có</span>'}</td>
        <td class="small">${b.last_note || ''}</td>
      </tr>`;
    }).join('') || '<tr><td colspan="5" class="small">Bấm "▶ Bật Radar" để nạp danh sách booking cần GV.</td></tr>';

    $('r_cancels').innerHTML = d.cancels.map(c => {
      const tone = c.verdict === 'STUDENT' ? 'good' : (c.verdict === 'BLOCKED' ? 'bad' : 'warn');
      const lbl = c.verdict === 'STUDENT' ? 'BẮT (HV HỦY)' : (c.verdict === 'BLOCKED' ? 'CHẶN' : 'CHỜ');
      return `<tr>
        <td><b>#${c.bid}</b><div class="small">${c.created_at}</div></td>
        <td><b>${c.teacher_name}</b><div class="small">${c.slot}</div></td>
        <td>${c.status_text}<div class="small">${c.note || '—'}</div></td>
        <td>Rev: <b>${fmt(c.revenue)}</b><br><span class="small">Inc: ${fmt(c.income)}</span></td>
        <td><span class="pill ${tone}">${lbl}</span><div class="small">${c.detail}</div></td>
      </tr>`;
    }).join('');

    if (d.logs.length) {
      $('r_console').innerHTML = d.logs.map(l =>
        `<div class="log-line lv-${l.level}"><span class="log-time">[${l.time}]</span>${l.msg}</div>`
      ).join('');
    }
    $('r_banned').innerHTML = d.banned.length
      ? '⛔ GV đang bị cấm tạm (do Ops gỡ): ' + d.banned.map(x => `<b>#${x.tid}</b> (còn ${x.rem}s)`).join(', ')
      : '';
  } catch (e) {}
}

// --- Mock Monitor Tab ---
async function trigger429(){
  await fetch('/api/mock/overload', {method:'POST', body: JSON.stringify({seconds: 8})});
  pollMonitor();
}
async function setAuto429(){
  await fetch('/api/mock/config', {method:'POST', body: JSON.stringify({auto_429_threshold: +$('m_thresh').value})});
}
async function resetWorld(){
  const seed = Math.floor(Math.random() * 9000) + 100;
  await fetch('/api/mock/reset', {method:'POST', body: JSON.stringify({seed})});
  pollRadar(); pollMonitor(); loadMockTeachers();
}
async function loadMockTeachers(){
  const list = await (await fetch('/api/mock/teachers')).json();
  $('m_teachers').innerHTML = list.map(t =>
    `<tr><td><b>${t.id}</b></td><td>${t.name}</td><td>${t.nationality}${t.region?' · '+t.region:''}</td><td>${t.gender}</td><td><b>${t.score}</b></td></tr>`
  ).join('');
}
async function pollMonitor(){
  try {
    const d = await (await fetch('/api/mock/metrics')).json();
    const total60 = d.series.reduce((a, x) => a + x.total, 0);
    const total429 = d.series.reduce((a, x) => a + x.r429, 0);
    const curRps = d.series[d.series.length - 1]?.total || 0;
    const avgMsVals = d.series.filter(x => x.avg_ms > 0).map(x => x.avg_ms);
    const avgMs = avgMsVals.length ? (avgMsVals.reduce((a,b)=>a+b,0)/avgMsVals.length).toFixed(1) : '0.0';

    $('m_kpis').innerHTML = [
      {v: curRps + ' req/s', l: 'Lưu lượng hiện tại'},
      {v: total60, l: 'Tổng request (60s qua)'},
      {v: total429, l: 'Số lần trả HTTP 429'},
      {v: avgMs + ' ms', l: 'Độ trễ TB Mock Server'},
      {v: d.teacher_count + ' GV', l: `Dữ liệu giả (seed ${d.seed})`},
    ].map(x => `<div class="kpi"><div class="v">${x.v}</div><div class="l">${x.l}</div></div>`).join('');

    const maxV = Math.max(...d.series.map(x => x.total), 6);
    $('m_chart').innerHTML = d.series.map(x => {
      const hOk = Math.round(100 * x.ok / maxV);
      const h429 = Math.round(100 * x.r429 / maxV);
      return `<div class="col" title="${x.label} · OK=${x.ok}, 429=${x.r429}, TB=${x.avg_ms}ms">
        ${h429 ? `<div class="seg-429" style="height:${Math.max(4, h429)}%"></div>` : ''}
        ${hOk ? `<div class="seg-ok" style="height:${Math.max(2, hOk)}%"></div>` : ''}
      </div>`;
    }).join('');
    $('m_status').innerHTML = d.force_429_rem > 0
      ? `<span class="pill bad">ĐANG GIẢ LẬP QUÁ TẢI 429 — còn ${d.force_429_rem} giây</span>`
      : `<span class="pill good">Mock Server đang hoạt động bình thường</span>`;

    $('m_events').innerHTML = d.events.map(e =>
      `<div style="padding:6px 0;border-bottom:1px dashed #e2e8f0;font-size:12px"><span class="small">${e.time}</span> · ${e.text}</div>`
    ).join('');
    const tr = await (await fetch('/api/mock/trace')).json();
    if ($('m_trace')) {
      $('m_trace').innerHTML = tr.slice(0, 20).map(x =>
        `<tr><td class="small">${x.time}</td><td><span class="pill blue">${x.caller}</span></td><td style="font-family:monospace;font-size:11.5px;word-break:break-all">${x.method} ${x.path}</td><td><span class="pill ${x.status===200?'good':'bad'}">${x.status}</span></td><td class="small">${x.ms}</td></tr>`
      ).join('') || '<tr><td colspan="5" class="small">Chưa có request nào. Hãy chạy Tab 1 hoặc bật Radar ở Tab 2.</td></tr>';
    }
  } catch (e) {}
}

if (new URLSearchParams(location.search).get('embed') === '1') {
  document.body.classList.add('embed');
}
initFinder();
loadMockTeachers();
pollRadar();
pollMonitor();
setInterval(pollRadar, 900);
setInterval(pollMonitor, 1000);
</script>
</body>
</html>
"""



# =====================================================================================
#  COMPANY DASHBOARD GIẢ LẬP (/company-dashboard) — CỔNG ADMIN LMS NỘI BỘ TƯƠNG TÁC
# =====================================================================================
COMPANY_DASHBOARD_HTML = r"""<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>EduCore Internal LMS — Mock Company Dashboard</title>
<style>
  * { box-sizing: border-box; }
  body { margin:0; font-family: -apple-system, "Segoe UI", Roboto, Arial, sans-serif;
         background:#f1f5f9; color:#0f172a; font-size:13px; }
  .topbar { background:linear-gradient(135deg,#064e3b 0%,#0f766e 60%,#0d9488 100%); color:#fff; padding:16px 20px; }
  body.embed .topbar { padding:11px 15px; }
  .topbar-in { max-width:1280px; margin:0 auto; display:flex; justify-content:space-between; align-items:center; gap:12px; flex-wrap:wrap; }
  .brand { display:flex; align-items:center; gap:10px; }
  .logo { width:32px; height:32px; border-radius:8px; background:rgba(255,255,255,.18); display:flex; align-items:center; justify-content:center; font-weight:800; font-size:15px; }
  .brand h1 { margin:0; font-size:16px; letter-spacing:-.2px; }
  .brand .sub { font-size:11.5px; opacity:.85; }
  body.embed .brand .sub, body.embed .ext-links { display:none; }
  .pill-mock { background:rgba(255,255,255,.16); border:1px solid rgba(255,255,255,.3); padding:3px 9px; border-radius:99px; font-size:11px; font-weight:600; }

  .wrap { max-width:1280px; margin:0 auto; padding:14px 16px 40px; }
  body.embed .wrap { padding:10px 12px 28px; }
  .nav { display:flex; gap:6px; margin-bottom:14px; flex-wrap:wrap; }
  .ntab { padding:8px 14px; border-radius:8px; background:#fff; border:1px solid #cbd5e1; cursor:pointer; font-weight:600; color:#475569; font-size:12.5px; }
  .ntab.active { background:#0f766e; color:#fff; border-color:#0f766e; }
  .pane { display:none; }
  .pane.active { display:block; }

  .card { background:#fff; border:1px solid #e2e8f0; border-radius:10px; padding:14px 15px; margin-bottom:14px; box-shadow:0 1px 2px rgba(15,23,42,.03); }
  .card h2 { margin:0 0 3px; font-size:14.5px; color:#0f172a; }
  .card .desc { font-size:12px; color:#64748b; margin-bottom:10px; }

  .toolbar { display:flex; gap:8px; flex-wrap:wrap; align-items:end; margin-bottom:10px; }
  .field { display:flex; flex-direction:column; gap:3px; }
  .field label { font-size:11px; font-weight:600; color:#475569; }
  select, input { padding:6px 8px; border:1px solid #cbd5e1; border-radius:6px; font-size:12.5px; background:#fff; }
  .btn { padding:7px 12px; border-radius:7px; border:0; font-weight:600; font-size:12px; cursor:pointer; display:inline-flex; align-items:center; gap:5px; }
  .btn-teal { background:#0f766e; color:#fff; } .btn-teal:hover { background:#0d9488; }
  .btn-red { background:#dc2626; color:#fff; } .btn-red:hover { background:#b91c1c; }
  .btn-amber { background:#d97706; color:#fff; } .btn-amber:hover { background:#b45309; }
  .btn-ghost { background:#fff; border:1px solid #cbd5e1; color:#1e293b; }
  .btn-sm { padding:4px 8px; font-size:11.5px; }

  .legend { display:flex; gap:10px; flex-wrap:wrap; font-size:11.5px; color:#475569; margin-bottom:8px; align-items:center; }
  .lg { display:inline-flex; align-items:center; gap:4px; }
  .sw { width:13px; height:13px; border-radius:3px; display:inline-block; border:1px solid #cbd5e1; }
  .sw-none { background:#f8fafc; }
  .sw-gray { background:#e2e8f0; border-color:#94a3b8; }
  .sw-blue { background:#dbeafe; border-color:#3b82f6; }
  .sw-show { background:#fee2e2; border-color:#dc2626; }
  .sw-hide { background:#fef3c7; border:1.5px dashed #d97706; }

  .cal-wrap { overflow:auto; max-height:460px; border:1px solid #e2e8f0; border-radius:8px; }
  table.cal { width:100%; border-collapse:collapse; font-size:11.5px; min-width:540px; }
  table.cal th { position:sticky; top:0; z-index:2; background:#f8fafc; padding:6px 4px; border-bottom:1px solid #cbd5e1; border-right:1px solid #e2e8f0; text-align:center; font-size:11px; color:#334155; }
  table.cal td { border-bottom:1px solid #f1f5f9; border-right:1px solid #f1f5f9; padding:2px; text-align:center; height:27px; }
  table.cal td.tm { background:#f8fafc; font-weight:700; color:#475569; width:54px; position:sticky; left:0; z-index:1; border-right:1px solid #cbd5e1; }
  .cell-btn { width:100%; height:22px; border-radius:4px; border:1px solid transparent; cursor:pointer; font-size:10.5px; font-weight:600; transition:.1s; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; padding:0 3px; }
  .cell-btn:hover { transform:scale(1.03); box-shadow:0 0 0 2px #0f766e55; }
  .c-none { background:#f8fafc; color:#cbd5e1; }
  .c-gray { background:#e2e8f0; color:#334155; border-color:#94a3b8; }
  .c-blue { background:#dbeafe; color:#1d4ed8; border-color:#60a5fa; }
  .c-show { background:#fee2e2; color:#b91c1c; border-color:#ef4444; }
  .c-hide { background:#fef3c7; color:#b45309; border:1.5px dashed #d97706; }

  table.data { width:100%; border-collapse:collapse; font-size:12px; }
  table.data th { text-align:left; font-size:10.5px; text-transform:uppercase; color:#64748b; padding:6px 7px; border-bottom:1px solid #e2e8f0; background:#f8fafc; }
  table.data td { padding:7px; border-bottom:1px solid #f1f5f9; vertical-align:top; }
  .pill { display:inline-block; padding:2px 7px; border-radius:99px; font-size:10.5px; font-weight:700; }
  .p-open { background:#dbeafe; color:#1d4ed8; }
  .p-assigned { background:#dcfce7; color:#15803d; }
  .p-bad { background:#fee2e2; color:#b91c1c; }
  .p-warn { background:#fef3c7; color:#b45309; }
  .small { font-size:11.5px; color:#64748b; }
  .grid2 { display:grid; grid-template-columns:1fr 1fr; gap:12px; }
  @media (max-width:760px) { .grid2 { grid-template-columns:1fr; } }

  .toast { position:fixed; bottom:14px; right:14px; background:#0f172a; color:#fff; padding:9px 14px; border-radius:8px; font-size:12px; display:none; z-index:99; box-shadow:0 8px 24px rgba(0,0,0,.22); max-width:380px; }
  tr.flash { animation:fl 1.4s ease; }
  @keyframes fl { 0%{background:#bbf7d0} 100%{background:transparent} }
</style>
</head>
<body>
<div class="topbar">
  <div class="topbar-in">
    <div class="brand">
      <div class="logo">E</div>
      <div>
        <h1>EduCore Internal LMS — Company Admin Portal</h1>
        <div class="sub">Hệ thống Dashboard công ty giả lập (Nguồn dữ liệu thật cho Ops Automation Tool đọc &amp; ghi qua HTTP API)</div>
      </div>
    </div>
    <div style="display:flex;gap:8px;align-items:center">
      <span class="pill-mock" id="c_seed">MOCK SANDBOX</span>
      <div class="ext-links" style="display:flex;gap:6px">
        <a class="btn btn-ghost btn-sm" href="/split" style="text-decoration:none">◫ Mở Split-Screen</a>
        <a class="btn btn-ghost btn-sm" href="/studio" style="text-decoration:none">🤖 Mở Ops Tool</a>
      </div>
    </div>
  </div>
</div>

<div class="wrap">
  <div class="nav">
    <div class="ntab active" data-t="t_cal">📅 Lịch tuần Giáo viên (Click sửa trực tiếp)</div>
    <div class="ntab" data-t="t_ops">📋 Bàn Ops: Booking &amp; Hủy ca</div>
    <div class="ntab" data-t="t_pri">🎯 Hồ sơ Ưu tiên HV (Hide)</div>
  </div>

  <!-- TAB 1: CALENDAR GRID -->
  <div class="pane active" id="t_cal">
    <div class="card">
      <h2>Quản lý Lịch rảnh &amp; Booking theo tuần của Giáo viên</h2>
      <div class="desc">Bấm trực tiếp vào bất kỳ ô 30 phút nào để thay đổi lịch trên Dashboard công ty, sau đó bấm <b>Quét lại</b> ở Tool 1 (bên phải) để kiểm chứng dữ liệu đồng bộ theo thời gian thực.</div>
      <div class="toolbar">
        <div class="field" style="min-width:140px">
          <label>Tìm nhanh GV</label>
          <input id="c_tsearch" placeholder="Tên hoặc ID..." oninput="filterTeachers()">
        </div>
        <div class="field" style="min-width:230px;flex:1">
          <label>Chọn Giáo viên (<span id="c_tcount">0</span> GV)</label>
          <select id="c_tid" onchange="loadTeacherWeek()"></select>
        </div>
        <div class="field" style="min-width:210px">
          <label>Chọn Tuần</label>
          <select id="c_week" onchange="loadTeacherWeek()"></select>
        </div>
        <div class="field" style="min-width:190px">
          <label>Hành động khi click ô lịch</label>
          <select id="c_mode">
            <option value="cycle">Xoay vòng (Trống→Mở→Show→Hide)</option>
            <option value="gray">Đặt: Mở lịch rảnh (Xám)</option>
            <option value="red_show">Đặt: HV Cố định Show (Đỏ)</option>
            <option value="red_hide_ops">Đặt: HV Cố định Hide (Ops)</option>
            <option value="red_hide_sys">Đặt: HV Cố định Hide (Hệ thống)</option>
            <option value="none">Đặt: Đóng lịch (Trống)</option>
          </select>
        </div>
      </div>
      <div class="legend">
        <span class="lg"><i class="sw sw-none"></i> Đóng lịch</span>
        <span class="lg"><i class="sw sw-gray"></i> Mở lịch (rảnh)</span>
        <span class="lg"><i class="sw sw-blue"></i> HV thường</span>
        <span class="lg"><i class="sw sw-show"></i> HV cố định (Show · Chặn)</span>
        <span class="lg"><i class="sw sw-hide"></i> HV cố định (Hide · Cảnh báo)</span>
      </div>
      <div class="cal-wrap" id="c_calwrap">Đang tải lịch tuần...</div>
    </div>
  </div>

  <!-- TAB 2: OPS DESK -->
  <div class="pane" id="t_ops">
    <div class="grid2">
      <div class="card">
        <h2>Ghi nhận ca hủy trên LMS (Tạo nguồn Bù Rate)</h2>
        <div class="desc">Thao tác như nhân viên Ops/Hệ thống hủy lớp — nếu Radar ở bên phải đang bật, nó sẽ tự quét thấy ca mới trong &lt;0.5s.</div>
        <div class="toolbar">
          <div class="field" style="flex:1;min-width:150px">
            <label>Khung giờ</label>
            <select id="o_cslot"></select>
          </div>
          <div class="field" style="flex:1;min-width:150px">
            <label>Giáo viên bị hủy</label>
            <select id="o_ctid"></select>
          </div>
        </div>
        <div class="toolbar">
          <div class="field" style="flex:1;min-width:220px">
            <label>Loại hủy (Revenue vs Income)</label>
            <select id="o_ckind">
              <option value="student_100">✅ Học viên hủy · 100% Comp (Rev &gt; 0, Inc &gt; 0)</option>
              <option value="student_50">✅ Học viên hủy · 50% Comp (Rev &gt; 0, Inc = 0)</option>
              <option value="ops_fake">🛡️ Ops hủy giả dạng "HV hủy" (Rev = 0, Inc &gt; 0)</option>
              <option value="teacher_cancel">🛡️ Giáo viên hủy (No Comp · Rev = 0)</option>
              <option value="zero_comp">🛡️ 0% Compensation (Rev = 0)</option>
              <option value="race_loss">⚡ HV hủy nhưng GV bị tranh mất (Race Condition)</option>
            </select>
          </div>
          <button class="btn btn-amber" onclick="opsCancel()">⚡ Ghi nhận ca hủy</button>
        </div>
      </div>

      <div class="card">
        <h2>Tạo Booking cần tìm GV (Hôm nay)</h2>
        <div class="desc">Booking mới tạo sẽ tự xuất hiện trên cả Dashboard công ty lẫn hàng chờ của Radar Tool.</div>
        <div class="toolbar">
          <div class="field" style="flex:1;min-width:170px">
            <label>Khung giờ &amp; Chương trình</label>
            <select id="o_bslot"></select>
          </div>
          <div class="field" style="width:120px">
            <label>Mã HV (tùy chọn)</label>
            <input id="o_bstu" placeholder="vd: HV68888">
          </div>
          <button class="btn btn-teal" onclick="opsCreateBooking()">➕ Tạo Booking</button>
        </div>
      </div>
    </div>

    <div class="card">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px">
        <div>
          <h2>Danh sách Booking hôm nay trên Dashboard Công ty</h2>
          <div class="desc" style="margin-bottom:0">Khi Tool Radar bắn POST gán thành công, tên GV sẽ tự nhảy vào bảng này. Bạn có thể bấm <b>Gỡ GV</b> để thử cơ chế Radar phát hiện Ops gỡ.</div>
        </div>
        <span class="small" id="o_sync">Đang đồng bộ...</span>
      </div>
      <div style="overflow-x:auto">
        <table class="data">
          <thead><tr><th>Booking</th><th>Khung giờ &amp; Môn</th><th>Trạng thái</th><th>GV phụ trách</th><th>Thao tác Ops</th></tr></thead>
          <tbody id="o_bookings"></tbody>
        </table>
      </div>
    </div>

    <div class="card">
      <h2>Nhật ký Ca hủy trên LMS (/booking/list?status=7)</h2>
      <div class="desc">Dữ liệu gốc mà History-First Radar đang đọc liên tục qua HTTP.</div>
      <div style="overflow-x:auto">
        <table class="data">
          <thead><tr><th>Mã hủy</th><th>Giáo viên &amp; Giờ</th><th>Lý do hiển thị</th><th>Revenue / Income</th><th>Phân loại</th></tr></thead>
          <tbody id="o_cancels"></tbody>
        </table>
      </div>
    </div>
  </div>

  <!-- TAB 3: STUDENT PRIORITY -->
  <div class="pane" id="t_pri">
    <div class="card">
      <h2>Hồ sơ Thời gian học Ưu tiên (Chế độ Hide)</h2>
      <div class="desc">Đối chiếu trực tiếp khi Tool 1 báo cảnh báo <b>có Hide</b> (Hệ thống tự gán vs Ops chủ động cài).</div>
      <div class="toolbar">
        <div class="field" style="min-width:240px">
          <label>Lọc theo Mã HV hoặc Tên GV</label>
          <input id="p_search" placeholder="vd: HV50001 hoặc Nguyễn..." oninput="renderPriorities()">
        </div>
      </div>
      <div style="overflow-x:auto;max-height:460px">
        <table class="data">
          <thead><tr><th>Mã HV</th><th>Chương trình</th><th>Thứ &amp; Giờ</th><th>GV Cố định</th><th>Nguồn cài đặt</th></tr></thead>
          <tbody id="p_rows"></tbody>
        </table>
      </div>
    </div>
  </div>
</div>

<div class="toast" id="toast"></div>

<script>
const $ = id => document.getElementById(id);
const fmt = n => Number(n || 0).toLocaleString('vi-VN');
let OVERVIEW = null, PREV_ASSIGNED = {}, INITIALIZED = false;

if (new URLSearchParams(location.search).get('embed') === '1') {
  document.body.classList.add('embed');
}

document.querySelectorAll('.ntab').forEach(t => t.onclick = () => {
  document.querySelectorAll('.ntab').forEach(x => x.classList.toggle('active', x === t));
  document.querySelectorAll('.pane').forEach(x => x.classList.toggle('active', x.id === t.dataset.t));
});

function showToast(msg){
  const el = $('toast');
  el.textContent = msg;
  el.style.display = 'block';
  clearTimeout(window._tt);
  window._tt = setTimeout(() => el.style.display = 'none', 3200);
}

function filterTeachers(){
  if (!OVERVIEW) return;
  const q = ($('c_tsearch').value || '').trim().toLowerCase();
  const cur = $('c_tid').value;
  const list = OVERVIEW.teachers.filter(t => !q || String(t.id).includes(q) || t.name.toLowerCase().includes(q));
  $('c_tcount').textContent = list.length;
  $('c_tid').innerHTML = list.map(t =>
    `<option value="${t.id}">[#${t.id}] ${t.name} · ${t.nationality} (${t.score}đ)</option>`
  ).join('');
  if (list.some(t => String(t.id) === cur)) $('c_tid').value = cur;
  if (list.length) loadTeacherWeek();
}

async function loadTeacherWeek(){
  const tid = $('c_tid').value, mon = $('c_week').value;
  if (!tid || !mon) return;
  const d = await (await fetch(`/api/company/teacher-week?teacher_id=${tid}&monday=${mon}`)).json();
  if (d.error) { $('c_calwrap').innerHTML = `<div style="padding:12px">${d.error}</div>`; return; }

  let h = `<table class="cal"><thead><tr><th>Giờ</th>`;
  d.days.forEach(x => h += `<th>${x.label}<div style="font-weight:400;color:#64748b">${x.short}</div></th>`);
  h += `</tr></thead><tbody>`;

  d.times.forEach(tm => {
    h += `<tr><td class="tm">${tm}</td>`;
    d.days.forEach(day => {
      const k = `${day.date} ${tm}`;
      const c = d.cells[k] || {state:'none'};
      let cls = 'c-none', lbl = '·';
      if (c.state === 'gray') { cls = 'c-gray'; lbl = 'Mở'; }
      else if (c.state === 'blue') { cls = 'c-blue'; lbl = c.code || 'Thường'; }
      else if (c.state === 'red') {
        if (c.mode === 'hide') { cls = 'c-hide'; lbl = 'Hide ' + (c.code || ''); }
        else { cls = 'c-show'; lbl = 'Show ' + (c.code || ''); }
      }
      const tip = `${day.label} ${day.short} ${tm} · ${c.state}${c.mode ? ' ('+c.mode+')' : ''}${c.code ? ' · '+c.code : ''}`;
      h += `<td><button class="cell-btn ${cls}" title="${tip}" onclick="toggleCell(${d.teacher.id}, '${k}')">${lbl}</button></td>`;
    });
    h += `</tr>`;
  });
  h += `</tbody></table>`;
  $('c_calwrap').innerHTML = h;
}

async function toggleCell(tid, dtKey){
  const target = $('c_mode').value;
  const r = await (await fetch('/api/company/toggle-cell', {
    method:'POST',
    body: JSON.stringify({teacher_id: tid, dt: dtKey, target})
  })).json();
  if (r.ok) {
    showToast(r.msg + ' — Bấm Quét lại ở Tool 1 để kiểm chứng!');
    loadTeacherWeek();
    refreshOverview();
  } else {
    showToast(r.msg || 'Lỗi cập nhật');
  }
}

async function opsCreateBooking(){
  const r = await (await fetch('/api/company/ops-action', {
    method:'POST',
    body: JSON.stringify({action:'create_booking', slot:$('o_bslot').value, student_code:$('o_bstu').value})
  })).json();
  $('o_bstu').value = '';
  showToast(r.msg);
  refreshOverview();
}

async function opsRemoveTeacher(bid){
  const r = await (await fetch('/api/company/ops-action', {
    method:'POST',
    body: JSON.stringify({action:'remove_teacher', booking_id: bid})
  })).json();
  showToast(r.msg);
  refreshOverview();
}

async function opsCancel(){
  const r = await (await fetch('/api/company/ops-action', {
    method:'POST',
    body: JSON.stringify({
      action:'cancel_session',
      slot:$('o_cslot').value,
      teacher_id:$('o_ctid').value,
      kind:$('o_ckind').value,
    })
  })).json();
  showToast(r.msg);
  refreshOverview();
}

function renderPriorities(){
  if (!OVERVIEW) return;
  const q = ($('p_search').value || '').trim().toLowerCase();
  const rows = OVERVIEW.priorities.filter(x =>
    !q || x.code.toLowerCase().includes(q) || x.teacher_name.toLowerCase().includes(q) || x.program.toLowerCase().includes(q)
  );
  $('p_rows').innerHTML = rows.map(r => `<tr>
    <td><b>${r.code}</b></td>
    <td>${r.program}</td>
    <td><b>${r.days}</b> · ${r.time}</td>
    <td>${r.teacher_name}</td>
    <td><span class="pill ${r.kind==='system'?'p-assigned':'p-warn'}">${r.ops}</span></td>
  </tr>`).join('') || '<tr><td colspan="5" class="small">Không có bản ghi khớp bộ lọc.</td></tr>';
}

async function refreshOverview(){
  try {
    const d = await (await fetch('/api/company/overview')).json();
    const seedChanged = OVERVIEW && OVERVIEW.seed !== d.seed;
    OVERVIEW = d;
    $('c_seed').textContent = `MOCK SANDBOX · SEED ${d.seed}`;

    if (!INITIALIZED || seedChanged) {
      INITIALIZED = true;
      $('c_week').innerHTML = d.weeks.map(w =>
        `<option value="${w.monday}" ${w.monday===d.current_monday?'selected':''}>${w.label}</option>`
      ).join('');
      const slotOpts = d.slots_presets.map(s => `<option value="${s.key}">${s.label}</option>`).join('');
      $('o_cslot').innerHTML = slotOpts;
      $('o_bslot').innerHTML = slotOpts;
      const vn = d.teachers.filter(t => t.nationality === 'Vietnamese');
      $('o_ctid').innerHTML = `<option value="">Ngẫu nhiên (GV Việt Nam)</option>` + vn.map(t =>
        `<option value="${t.id}">[#${t.id}] ${t.name}</option>`
      ).join('');
      filterTeachers();
    }

    $('o_bookings').innerHTML = d.bookings.map(b => {
      const justAssigned = b.status === 'assigned' && PREV_ASSIGNED[b.id] !== b.teacher_id;
      PREV_ASSIGNED[b.id] = b.teacher_id;
      return `<tr class="${justAssigned ? 'flash' : ''}">
        <td><b>#${b.id}</b><div class="small">${b.student_code}</div></td>
        <td><b>${b.slot_label}</b><div class="small">${b.program}</div></td>
        <td><span class="pill ${b.status==='assigned'?'p-assigned':'p-open'}">${b.status==='assigned'?'ĐÃ CÓ GV':'ĐANG CHỜ GV'}</span></td>
        <td>${b.teacher_name ? `<b>${b.teacher_name}</b> (#${b.teacher_id})` : '<span class="small">— chưa gán —</span>'}</td>
        <td>${b.status==='assigned'
          ? `<button class="btn btn-red btn-sm" onclick="opsRemoveTeacher('${b.id}')">Gỡ GV (Ops)</button>`
          : '<span class="small">Chờ gán</span>'}</td>
      </tr>`;
    }).join('');

    $('o_cancels').innerHTML = d.cancels.map(c => `<tr>
      <td><b>#${c.bid}</b><div class="small">${c.created_at}</div></td>
      <td><b>${c.teacher_name}</b><div class="small">${c.slot}</div></td>
      <td>${c.status_text}<div class="small">${c.note || '—'}</div></td>
      <td>Rev: <b>${fmt(c.revenue)}</b><br><span class="small">Inc: ${fmt(c.income)}</span></td>
      <td><span class="pill ${c.verdict==='STUDENT'?'p-assigned':(c.verdict==='BLOCKED'?'p-bad':'p-warn')}">${c.verdict==='STUDENT'?'HỢP LỆ (BÙ RATE)':'KHÔNG BÙ RATE'}</span></td>
    </tr>`).join('');

    $('o_sync').textContent = 'Đồng bộ lúc ' + new Date().toLocaleTimeString('vi-VN');
    renderPriorities();
  } catch (e) {}
}

refreshOverview();
setInterval(refreshOverview, 1500);
</script>
</body>
</html>
"""


# =====================================================================================
#  TRANG CHIA ĐÔI MÀN HÌNH 50/50 + LIVE API TRACE (/ và /split)
# =====================================================================================
SPLIT_HTML = r"""<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ops Automation Studio — Interactive Split-Screen Portfolio Demo</title>
<style>
  * { box-sizing: border-box; }
  html, body { margin:0; height:100%; overflow:hidden; font-family: -apple-system, "Segoe UI", Roboto, Arial, sans-serif; background:#0f172a; color:#e2e8f0; }
  .shell { display:flex; flex-direction:column; height:100vh; }

  .bar { height:48px; flex:none; background:#0f172a; border-bottom:1px solid #1e293b; padding:0 14px;
         display:flex; align-items:center; justify-content:space-between; gap:10px; }
  .bar-l { display:flex; align-items:center; gap:10px; min-width:0; }
  .bar-title { font-weight:700; font-size:13.5px; color:#f8fafc; white-space:nowrap; }
  .sandbox-tag { font-size:11px; background:#1e293b; color:#94a3b8; border:1px solid #334155; padding:2px 8px; border-radius:99px; white-space:nowrap; }
  .bar-m { display:flex; gap:4px; background:#1e293b; padding:3px; border-radius:8px; }
  .vbtn { background:transparent; color:#cbd5e1; border:0; padding:5px 10px; border-radius:6px; font-size:12px; font-weight:600; cursor:pointer; }
  .vbtn.active { background:#2563eb; color:#fff; }
  .bar-r { display:flex; gap:6px; align-items:center; }
  .sbtn { padding:5px 10px; border-radius:6px; border:1px solid #334155; background:#1e293b; color:#e2e8f0; font-size:12px; font-weight:600; cursor:pointer; white-space:nowrap; }
  .sbtn:hover { background:#334155; }
  .sbtn-amber { background:#b45309; border-color:#d97706; color:#fff; }
  .sbtn-amber:hover { background:#d97706; }

  .main { flex:1; min-height:0; display:flex; background:#1e293b; gap:2px; }
  .pane { flex:1; min-width:0; display:flex; flex-direction:column; background:#fff; }
  .pane.hidden { display:none; }
  .pane-hdr { height:28px; flex:none; padding:0 12px; display:flex; align-items:center; justify-content:space-between; font-size:11.5px; font-weight:700; letter-spacing:.2px; }
  .pane-hdr.left { background:#ecfdf5; color:#065f46; border-bottom:1px solid #a7f3d0; }
  .pane-hdr.right { background:#eff6ff; color:#1e40af; border-bottom:1px solid #bfdbfe; }
  .pane-hdr a { color:inherit; opacity:.75; text-decoration:none; font-weight:600; }
  .pane-hdr a:hover { opacity:1; text-decoration:underline; }
  iframe { flex:1; width:100%; border:0; background:#fff; }

  .trace { height:195px; flex:none; background:#0b1220; border-top:2px solid #1e293b; display:flex; flex-direction:column; }
  .trace.collapsed { height:34px; }
  .trace-hdr { height:34px; flex:none; padding:0 12px; display:flex; align-items:center; justify-content:space-between; background:#0f172a; border-bottom:1px solid #1e293b; font-size:12px; }
  .trace-filters { display:flex; gap:5px; align-items:center; }
  .tf { padding:2px 8px; border-radius:99px; font-size:11px; border:1px solid #334155; background:transparent; color:#94a3b8; cursor:pointer; }
  .tf.active { background:#2563eb; border-color:#2563eb; color:#fff; }
  .trace-body { flex:1; overflow:auto; font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace; font-size:11.5px; }
  .trace-body table { width:100%; border-collapse:collapse; }
  .trace-body th { position:sticky; top:0; background:#0f172a; color:#64748b; text-align:left; padding:4px 8px; font-size:10.5px; border-bottom:1px solid #1e293b; }
  .trace-body td { padding:4px 8px; border-bottom:1px solid rgba(255,255,255,.04); white-space:nowrap; }
  .trace-body tr { cursor:pointer; }
  .trace-body tr:hover { background:rgba(56,189,248,.08); }
  .st-ok { color:#4ade80; font-weight:700; }
  .st-429 { color:#f87171; font-weight:700; }
  .c-tag { padding:1px 6px; border-radius:4px; font-size:10.5px; font-weight:600; }
  .c-finder { background:#1d4ed833; color:#60a5fa; }
  .c-radar { background:#05966933; color:#34d399; }
  .c-other { background:#334155; color:#cbd5e1; }
  .prev-col { max-width:360px; overflow:hidden; text-overflow:ellipsis; color:#94a3b8; }

  .modal-bg { position:fixed; inset:0; background:rgba(2,6,23,.72); display:none; align-items:center; justify-content:center; z-index:99; padding:16px; }
  .modal { background:#0f172a; color:#e2e8f0; border:1px solid #334155; border-radius:10px; max-width:740px; width:100%; max-height:82vh; display:flex; flex-direction:column; }
  .modal-h { padding:12px 15px; border-bottom:1px solid #1e293b; display:flex; justify-content:space-between; align-items:center; }
  .modal-b { padding:14px 15px; overflow:auto; font-family:ui-monospace,Consolas,monospace; font-size:12px; }
  pre { background:#020617; padding:10px; border-radius:6px; overflow:auto; margin:6px 0 12px; color:#93c5fd; white-space:pre-wrap; word-break:break-word; }

  @media (max-width: 920px) {
    .sandbox-tag { display:none; }
    .main { flex-direction:column; }
  }
</style>
</head>
<body>
<div class="shell">
  <div class="bar">
    <div class="bar-l">
      <span class="bar-title">Ops Automation Studio · Live Demo</span>
      <span class="sandbox-tag">Môi trường Sandbox · 100% Mock Data</span>
    </div>
    <div class="bar-m">
      <button class="vbtn active" id="vm_split" onclick="setView('split')">◫ Chia đôi 50/50</button>
      <button class="vbtn" id="vm_left" onclick="setView('left')">🏢 Company Dashboard</button>
      <button class="vbtn" id="vm_right" onclick="setView('right')">🤖 Ops Tool</button>
    </div>
    <div class="bar-r">
      <button class="sbtn sbtn-amber" onclick="fire429()">⚡ Giả lập 429</button>
      <button class="sbtn" onclick="resetSandbox()">↻ Reset Data</button>
      <button class="sbtn" id="btn_tr_toggle" onclick="toggleTrace()">📡 Ẩn API Trace</button>
    </div>
  </div>

  <div class="main">
    <div class="pane" id="pane_left">
      <div class="pane-hdr left">
        <span>🏢 BÊN TRÁI: COMPANY DASHBOARD GIẢ LẬP (NGUỒN DỮ LIỆU LMS)</span>
        <a href="/company-dashboard" target="_blank">Mở tab riêng ↗</a>
      </div>
      <iframe id="fr_company" src="/company-dashboard?embed=1"></iframe>
    </div>
    <div class="pane" id="pane_right">
      <div class="pane-hdr right">
        <span>🤖 BÊN PHẢI: OPS AUTOMATION TOOL (ĐỌC &amp; GHI QUA HTTP API)</span>
        <a href="/studio" target="_blank">Mở tab riêng ↗</a>
      </div>
      <iframe id="fr_tool" src="/studio?embed=1"></iframe>
    </div>
  </div>

  <div class="trace" id="trace_box">
    <div class="trace-hdr">
      <div style="display:flex;align-items:center;gap:10px">
        <b style="color:#38bdf8">📡 LIVE API &amp; NETWORK TRACE</b>
        <span style="color:#64748b" id="tr_count">0 requests vào /mock/</span>
        <span style="color:#64748b;font-size:11px">(Bấm vào từng dòng để xem JSON thật)</span>
      </div>
      <div class="trace-filters">
        <button class="tf active" data-f="all" onclick="setFilter('all')">Tất cả</button>
        <button class="tf" data-f="finder" onclick="setFilter('finder')">Finder</button>
        <button class="tf" data-f="radar" onclick="setFilter('radar')">Radar</button>
        <button class="tf" data-f="post" onclick="setFilter('post')">POST (Ghi)</button>
        <button class="tf" data-f="429" onclick="setFilter('429')">HTTP 429</button>
      </div>
    </div>
    <div class="trace-body">
      <table>
        <thead><tr><th>Thời gian</th><th>Nguồn gọi</th><th>Method &amp; Endpoint</th><th>Status</th><th>Độ trễ</th><th>JSON trả về (bấm xem chi tiết)</th></tr></thead>
        <tbody id="tr_rows"></tbody>
      </table>
    </div>
  </div>
</div>

<div class="modal-bg" id="jmodal" onclick="if(event.target===this)this.style.display='none'">
  <div class="modal">
    <div class="modal-h">
      <b id="jm_title">API Payload Inspector</b>
      <button class="sbtn" onclick="document.getElementById('jmodal').style.display='none'">Đóng</button>
    </div>
    <div class="modal-b" id="jm_body"></div>
  </div>
</div>

<script>
let TRACE_DATA = [], CUR_FILTER = 'all';

function setView(mode){
  document.getElementById('pane_left').classList.toggle('hidden', mode === 'right');
  document.getElementById('pane_right').classList.toggle('hidden', mode === 'left');
  ['split','left','right'].forEach(m => document.getElementById('vm_'+m).classList.toggle('active', m === mode));
}

function toggleTrace(){
  const box = document.getElementById('trace_box');
  box.classList.toggle('collapsed');
  document.getElementById('btn_tr_toggle').textContent = box.classList.contains('collapsed') ? '📡 Hiện API Trace' : '📡 Ẩn API Trace';
}

function setFilter(f){
  CUR_FILTER = f;
  document.querySelectorAll('.tf').forEach(b => b.classList.toggle('active', b.dataset.f === f));
  renderTrace();
}

async function fire429(){
  await fetch('/api/mock/overload', {method:'POST', body: JSON.stringify({seconds: 8})});
}

async function resetSandbox(){
  const seed = Math.floor(Math.random() * 9000) + 100;
  await fetch('/api/mock/reset', {method:'POST', body: JSON.stringify({seed})});
  document.getElementById('fr_company').contentWindow.location.reload();
  document.getElementById('fr_tool').contentWindow.location.reload();
}

function openTrace(id){
  const item = TRACE_DATA.find(x => x.id === id);
  if (!item) return;
  document.getElementById('jm_title').textContent = `${item.method} ${item.path} · HTTP ${item.status} (${item.ms}ms)`;
  let prettyResp = item.full;
  try { prettyResp = JSON.stringify(JSON.parse(item.full), null, 2); } catch(e) {}
  let prettyReq = item.req;
  try { if (item.req) prettyReq = JSON.stringify(JSON.parse(item.req), null, 2); } catch(e) {}
  document.getElementById('jm_body').innerHTML =
    `<div><b>Caller:</b> ${item.caller} · <b>Time:</b> ${item.time}</div>`
    + (prettyReq ? `<div style="margin-top:8px"><b>Request JSON Body:</b></div><pre>${prettyReq.replace(/</g,'&lt;')}</pre>` : '')
    + `<div style="margin-top:8px"><b>Response JSON:</b></div><pre>${prettyResp.replace(/</g,'&lt;')}</pre>`;
  document.getElementById('jmodal').style.display = 'flex';
}

function renderTrace(){
  const rows = TRACE_DATA.filter(x => {
    if (CUR_FILTER === 'finder') return x.caller.toLowerCase().includes('finder');
    if (CUR_FILTER === 'radar') return x.caller.toLowerCase().includes('radar');
    if (CUR_FILTER === 'post') return x.method === 'POST';
    if (CUR_FILTER === '429') return x.status === 429;
    return true;
  });
  document.getElementById('tr_count').textContent = `${TRACE_DATA.length} requests gần nhất vào /mock/`;
  document.getElementById('tr_rows').innerHTML = rows.map(x => {
    const ccls = x.caller.includes('Finder') ? 'c-finder' : (x.caller.includes('Radar') ? 'c-radar' : 'c-other');
    return `<tr onclick="openTrace(${x.id})">
      <td style="color:#64748b">${x.time}</td>
      <td><span class="c-tag ${ccls}">${x.caller}</span></td>
      <td><b style="color:${x.method==='POST'?'#fbbf24':'#38bdf8'}">${x.method}</b> ${x.path}</td>
      <td class="${x.status===200?'st-ok':'st-429'}">${x.status}</td>
      <td style="color:#94a3b8">${x.ms} ms</td>
      <td class="prev-col">${x.preview.replace(/</g,'&lt;')}</td>
    </tr>`;
  }).join('') || '<tr><td colspan="6" style="color:#64748b;padding:10px">Chưa có HTTP request nào đi qua /mock/. Hãy thử bấm "Bắt đầu tìm giáo viên" hoặc "Bật Radar" ở khung bên phải!</td></tr>';
}

async function pollTrace(){
  try {
    TRACE_DATA = await (await fetch('/api/mock/trace')).json();
    renderTrace();
  } catch (e) {}
}

pollTrace();
setInterval(pollTrace, 1000);
</script>
</body>
</html>
"""


# =====================================================================================
#  HTTP SERVER (PHỤC VỤ CẢ WEB UI LẪN MOCK DASHBOARD API)
# =====================================================================================
class AppHandler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _send(self, code, body, ctype="application/json; charset=utf-8", extra_headers=None):
        raw = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(raw)))
        if extra_headers:
            for k, v in extra_headers.items():
                self.send_header(k, v)
        self.end_headers()
        self.wfile.write(raw)

    def _send_json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False))

    def _read_json(self):
        n = int(self.headers.get("Content-Length", 0) or 0)
        return json.loads(self.rfile.read(n).decode("utf-8")) if n else {}

    def _handle_mock_guard(self, method="GET", req_body=None):
        t0 = time.perf_counter()
        time.sleep(random.uniform(*MOCK.latency_ms) / 1000.0)
        if MOCK.should_429():
            ms = (time.perf_counter() - t0) * 1000.0
            err_obj = {"error": "Too Many Requests (simulated overload)"}
            MOCK.record_http(429, ms)
            caller = self.headers.get("X-Caller") or "Browser/UI"
            MOCK.record_trace(caller, method, self.path, 429, ms, req_body=req_body, resp_obj=err_obj)
            self._send(429, json.dumps(err_obj), extra_headers={"Retry-After": "4"})
            return None
        return t0

    def do_GET(self):
        global LAST_UI_ACTIVITY
        u = urlparse(self.path)
        qs = parse_qs(u.query)
        p = u.path

        if not p.startswith("/mock/"):
            LAST_UI_ACTIVITY = time.time()

        # --- Web UI Pages ---
        if p in ("/", "/index.html", "/split"):
            return self._send(200, SPLIT_HTML, "text/html; charset=utf-8")
        if p == "/studio":
            return self._send(200, HTML_PAGE, "text/html; charset=utf-8")
        if p == "/company-dashboard":
            return self._send(200, COMPANY_DASHBOARD_HTML, "text/html; charset=utf-8")

        # --- Company Dashboard Interactive APIs ---
        if p == "/api/company/overview":
            return self._send_json(MOCK.company_overview())
        if p == "/api/company/teacher-week":
            tid = qs.get("teacher_id", [""])[0]
            mon_s = qs.get("monday", [""])[0]
            mon = datetime.strptime(mon_s[:10], "%Y-%m-%d").date() if mon_s else week_monday(date.today())
            return self._send_json(MOCK.company_teacher_week(tid, mon))

        # --- Finder App APIs ---
        if p == "/api/finder/programs":
            return self._send_json(PROGRAMS)
        if p == "/api/finder/status":
            jid = qs.get("job", [""])[0]
            j = FINDER_JOBS.get(jid) or {"error": "Không tìm thấy phiên quét."}
            return self._send_json({
                "stage": j.get("stage"), "done": j.get("done"), "total": j.get("total"),
                "result": j.get("result"), "error": j.get("error"),
                "rate": round(FINDER_CTRL.rate, 1), "sent": FINDER_CTRL.sent,
                "slow": FINDER_CTRL.slowed, "note": FINDER_CTRL.msg,
                "pause": max(0, int(FINDER_CTRL.pause_until - time.time())),
                "ctrl_log": list(FINDER_CTRL.history)[:12],
            })
        if p == "/api/finder/csv":
            jid = qs.get("job", [""])[0]
            j = FINDER_JOBS.get(jid)
            if not j or not j.get("result"):
                return self._send(404, "Not found", "text/plain")
            res = j["result"]
            buf = io.StringIO()
            w = csv.writer(buf)
            w.writerow(["teacher_id", "name", "gender", "nationality", "region", "score", "covered", "past", "future"])
            for x in res["results"]:
                w.writerow([x["id"], x["name"], x["gender"], x["nat"], x["region"], x["score"],
                            f"{x['n']}/{res['total']}", x["past"], x["fut"]])
            return self._send(200, "\ufeff" + buf.getvalue(), "text/csv; charset=utf-8",
                              {"Content-Disposition": f'attachment; filename="teachers_{jid}.csv"'})

        # --- Radar App APIs ---
        if p == "/api/radar/state":
            return self._send_json(RADAR.get_state())

        # --- Mock Monitor & Live API Trace ---
        if p == "/api/mock/metrics":
            return self._send_json(MOCK.get_metrics())
        if p == "/api/mock/trace":
            return self._send_json(MOCK.get_trace())
        if p == "/api/mock/teachers":
            with MOCK.lock:
                items = list(MOCK.teachers.values())[:25]
            return self._send_json(items)

        # --- LOCAL MOCK DASHBOARD ENDPOINTS (chịu latency, 429 & ghi API Trace thật) ---
        if p.startswith("/mock/"):
            t0 = self._handle_mock_guard(method="GET")
            if t0 is None:
                return
            if p == "/mock/api/get-teachers":
                st = datetime.strptime(qs["start"][0][:19], "%Y-%m-%dT%H:%M:%S")
                out = MOCK.api_get_teachers(st, qs.get("program_id", [""])[0], int(qs.get("page", ["1"])[0]))
            elif p == "/mock/api/get-free-shifts":
                mon = datetime.strptime(qs["start"][0][:10], "%Y-%m-%d").date()
                out = MOCK.api_get_free_shifts(qs["teacher_id"][0], mon)
            elif p == "/mock/api/get-bookings":
                mon = datetime.strptime(qs["start"][0][:10], "%Y-%m-%d").date()
                out = MOCK.api_get_bookings(qs["teacher_id"][0], mon)
            elif p == "/mock/api/get-session-info":
                st = datetime.strptime(qs["start"][0][:19], "%Y-%m-%dT%H:%M:%S")
                out = MOCK.api_get_session_info(qs["teacher_id"][0], st)
            elif p == "/mock/api/student-priority":
                out = MOCK.api_student_priority(qs["id"][0], qs.get("program_id", [""])[0])
            elif p == "/mock/booking/list":
                out = MOCK.api_radar_booking_list(
                    booking_id=qs.get("booking_id", [None])[0],
                    status=qs.get("status", [None])[0],
                    teacher_id=qs.get("teacher_id", [None])[0],
                )
            elif p == "/mock/booking/update-teacher-form":
                out = MOCK.api_radar_update_form(qs["id"][0])
            elif p == "/mock/booking/get-teacher-follow-schedule":
                out = MOCK.api_radar_follow_schedule(qs["id"][0])
            else:
                return self._send(404, "Not found", "text/plain")
            ms = (time.perf_counter() - t0) * 1000.0
            MOCK.record_http(200, ms)
            caller = self.headers.get("X-Caller") or "Browser/UI"
            MOCK.record_trace(caller, "GET", self.path, 200, ms, resp_obj=out)
            return self._send_json(out)

        self._send(404, "Not found", "text/plain")

    def do_POST(self):
        global LAST_UI_ACTIVITY
        p = urlparse(self.path).path
        data = self._read_json()

        if not p.startswith("/mock/"):
            LAST_UI_ACTIVITY = time.time()

        # --- Company Dashboard Interactive Mutations ---
        if p == "/api/company/toggle-cell":
            return self._send_json(MOCK.company_toggle_cell(data.get("teacher_id"), data.get("dt"), data.get("target", "cycle")))
        if p == "/api/company/ops-action":
            return self._send_json(MOCK.company_ops_action(data.get("action"), data))

        if p == "/api/finder/start":
            return self._send_json({"job": start_finder_job(data)})
        if p == "/api/finder/stop":
            FINDER_CTRL.stop = True
            return self._send_json({"ok": True})
        if p == "/api/radar/start":
            RADAR.start(auto_sim=bool(data.get("auto_sim")))
            return self._send_json({"ok": True})
        if p == "/api/radar/stop":
            RADAR.stop()
            return self._send_json({"ok": True})
        if p == "/api/radar/autosim":
            RADAR.set_auto_sim(bool(data.get("enabled")))
            return self._send_json({"ok": True})
        if p == "/api/radar/inject":
            return self._send_json(MOCK.inject_scenario(data.get("scenario", "student_100"), data.get("slot")))
        if p == "/api/mock/overload":
            MOCK.trigger_overload(int(data.get("seconds", 8)))
            return self._send_json({"ok": True})
        if p == "/api/mock/config":
            MOCK.auto_429_threshold = max(0, int(data.get("auto_429_threshold", 0)))
            return self._send_json({"ok": True})
        if p == "/api/mock/reset":
            RADAR.stop()
            MOCK.reset(seed=data.get("seed"))
            return self._send_json({"ok": True})
        if p == "/mock/booking/assign-teacher":
            t0 = self._handle_mock_guard(method="POST", req_body=data)
            if t0 is None:
                return
            out = MOCK.api_radar_assign(data.get("booking_id"), data.get("teacher_id"), data.get("csrf"), data.get("record_number"))
            ms = (time.perf_counter() - t0) * 1000.0
            MOCK.record_http(200, ms)
            caller = self.headers.get("X-Caller") or "Browser/UI"
            MOCK.record_trace(caller, "POST", self.path, 200, ms, req_body=data, resp_obj=out)
            return self._send_json(out)

        self._send(404, "Not found", "text/plain")


# =====================================================================================
#  CHẾ ĐỘ CLI (DÀNH CHO QUAY DEMO TERMINAL NHANH)
# =====================================================================================
def run_cli_demo(port):
    global SERVER_BASE_URL
    srv = ThreadingHTTPServer(("127.0.0.1", port), AppHandler)
    actual_port = srv.server_address[1]
    SERVER_BASE_URL = f"http://127.0.0.1:{actual_port}"
    threading.Thread(target=srv.serve_forever, daemon=True).start()

    print("=" * 76)
    print("  OPS AUTOMATION STUDIO (CLI) · Chạy thật trên Local Mock Dashboard")
    print("=" * 76)

    print("\n[1/2] TÌM GIÁO VIÊN CỐ ĐỊNH — Quét T2 19:00 & T5 19:00 (English Junior 45M)")
    jid = start_finder_job({
        "program": "102", "slots": [{"d": 0, "t": "19:00"}, {"d": 3, "t": "19:00"}],
        "back": 2, "fwd": 2, "proof": 1, "cov": 0.5, "strict": "1", "target": 8, "rate": 16,
    })
    while True:
        j = FINDER_JOBS[jid]
        if j["result"] or j["error"]:
            break
        time.sleep(0.15)
    r = j["result"]
    print(f"    Kiểm tra {r['checked']}/{r['pool']} GV ({r['sent']} HTTP req trong {r['elapsed']}s) -> tìm thấy {len(r['results'])} GV phù hợp:")
    for x in r["results"][:5]:
        hide_note = f" | Hide: {x['warn'][0]['txt']}" if x["warn"] else ""
        print(f"    - [{x['id']}] {x['name']:<22} | {x['nat']:<11} | điểm {x['score']} | phủ {x['n']}/{r['total']} | quá khứ {x['past']}{hide_note}")

    print("\n[2/2] RADAR SĂN CA BÙ RATE — Bắn 4 kịch bản thực tế trên Mock Server")
    RADAR.start(auto_sim=False)
    time.sleep(0.6)
    for sc in ("ops_fake", "student_100", "student_50", "race_loss"):
        MOCK.inject_scenario(sc)
        time.sleep(0.8)
    RADAR.stop()
    for lg in reversed(list(RADAR.logs)[:14]):
        print(f"    [{lg['time']}] {lg['msg']}")
    st = RADAR.stats
    print(f"\n    Tổng kết Radar: Gán thành công={st['assign_ok']} | Chặn Ops hủy={st['blocked_ops']} | Thua đua={st['race_lost']}")
    print("=" * 76)
    srv.shutdown()


def _idle_watchdog(idle_seconds=600):
    """Tự dừng Radar nếu không có trình duyệt truy cập trong 10 phút (tối ưu cho Cloud miễn phí)."""
    while True:
        time.sleep(30)
        if RADAR.running and (time.time() - LAST_UI_ACTIVITY > idle_seconds):
            RADAR.log("warn", "💤 Không có tương tác UI trong 10 phút → tự dừng Radar để tiết kiệm tài nguyên.")
            RADAR.stop()


def main():
    global SERVER_BASE_URL
    ap = argparse.ArgumentParser(description="Ops Automation Studio — Interactive Portfolio Demo")
    ap.add_argument("--host", default="", help="Địa chỉ bind (mặc định 127.0.0.1 local, 0.0.0.0 khi có env PORT)")
    ap.add_argument("--port", type=int, default=8080, help="Cổng chạy web UI (mặc định 8080, ưu tiên env PORT)")
    ap.add_argument("--cli", action="store_true", help="Chạy mô phỏng nhanh trên terminal")
    ap.add_argument("--no-browser", action="store_true", help="Không tự mở trình duyệt")
    args = ap.parse_args()

    if args.cli:
        run_cli_demo(0)
        return

    env_port = os.environ.get("PORT")
    port = int(env_port) if env_port else args.port
    host = args.host or os.environ.get("HOST") or ("0.0.0.0" if env_port else "127.0.0.1")

    srv = ThreadingHTTPServer((host, port), AppHandler)
    SERVER_BASE_URL = f"http://127.0.0.1:{port}"
    display_host = "127.0.0.1" if host == "0.0.0.0" else host
    threading.Thread(target=_idle_watchdog, daemon=True).start()

    print(f"Ops Automation Studio đang chạy tại: http://{display_host}:{port}")
    print(f"  • Split-Screen 50/50 + Live API Trace : http://{display_host}:{port}/split")
    print(f"  • Company Dashboard giả lập (LMS)     : http://{display_host}:{port}/company-dashboard")
    print(f"  • Ops Automation Tool (độc lập)       : http://{display_host}:{port}/studio")
    print("Nhấn Ctrl+C để tắt.")
    if (not args.no_browser) and (not env_port):
        threading.Timer(0.8, lambda: webbrowser.open(f"http://{display_host}:{port}/split")).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nĐang dừng...")
        RADAR.stop()
        srv.server_close()


if __name__ == "__main__":
    main()
