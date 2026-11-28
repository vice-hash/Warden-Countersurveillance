#!/usr/bin/env python3
# WARDEN 2.9 — counter-surveillance desktop app
# sudo -E python3 warden.py     (monitor + raw BT)
# python3 warden.py             (managed scan, unprivileged)
# python3 warden.py --demo
import json, math, os, queue, random, re, shutil, socket, struct, subprocess
import sys, threading, time, traceback, zlib
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

APP, VERSION = "WARDEN", "2.9.5"
STATE = Path(os.environ.get("WARDEN_STATE") or (Path.home() / ".warden"))
STATE.mkdir(parents=True, exist_ok=True)
CONF = STATE / "config.json"
ERRLOG = STATE / "errors.log"

HIGH, UNK, MED, LOW = "HIGH", "UNK", "MED", "LOW"
TIER_ORDER = {HIGH: 0, UNK: 1, MED: 2, LOW: 3}
TIER_MARK = {HIGH: "!!", UNK: "??", MED: " !", LOW: "  "}

COL = dict(bg="#000000", panel="#060606", panel2="#0e0e0e", line="#1d1d1d",
           g="#63e6a0", g2="#1e6b45", dim="#4c4c4c", red="#ff4455",
           orange="#ff9a3c", yellow="#f5cd5a", green="#38d47a",
           cyan="#48cfe0", txt="#c9c9c9", white="#f2f2f2", bt="#4da3ff")
TIER_COL = {HIGH: COL["red"], UNK: COL["orange"], MED: COL["yellow"], LOW: COL["green"]}
FONT = ("DejaVu Sans Mono", 9)
FONT_B = ("DejaVu Sans Mono", 9, "bold")
FONT_H = ("DejaVu Sans Mono", 10, "bold")
FONT_T = ("DejaVu Sans", 15, "bold")
FONT_XS = ("DejaVu Sans", 7)
MODE_LABEL = {"bt": "BT", "wifi": "WIFI", "eth": "ETH", "all": "ALL"}
WANT = {"bt": ("bt",), "wifi": ("wifi",), "eth": ("eth",), "all": ("eth", "wifi", "bt")}
PAGES = {"1": "sweep", "2": "topo", "3": "ents", "4": "trace", "5": "asks", "6": "log", "7": "cfg"}
NAV = (("sweep","01  SWEEP","1"), ("topo","02  TOPOLOGY","2"), ("ents","03  ENTITIES","3"),
       ("trace","04  TRACE","4"), ("asks","05  ASK LOG","5"), ("log","06  LOG","6"),
       ("cfg","07  SETTINGS","7"))
SPIN_DPS = 55.0   # sweep degrees per second

CH_24 = list(range(1, 15))
CH_5 = [36,40,44,48,52,56,60,64,100,104,108,112,116,120,124,128,132,136,140,149,153,157,161,165]
CH_ALL = CH_24 + CH_5

# wired pressure set: management, storage, camera, IoT, remote-access
HOST_PORTS = (21,22,23,53,80,139,443,445,554,631,1883,3389,5000,5555,
              8000,8080,8081,8443,8554,9100,37777)
# admin surfaces that tend to dump a client table
CLIENT_PATHS = ("/", "/status", "/info", "/DHCPClientList", "/cgi-bin/status",
                "/cgi-bin/luci/", "/setup.cgi", "/system_status", "/api/status",
                "/cgi-bin/DHCPClientList", "/network", "/clients")
# SNMP tables: ARP/neighbour cache, IPv6 neighbour cache, LLDP and CDP remotes
ARP_OID = "1.3.6.1.2.1.4.22.1.2"
ARP6_OID = "1.3.6.1.2.1.4.35.1.4"
LLDP_OID = "1.0.8802.1.1.2.1.4.1.1.9"
CDP_OID = "1.3.6.1.4.1.9.9.23.1.2.1.1.6"

BT_MAJOR = {1:"BT-COMPUTER",2:"BT-PHONE",3:"BT-LAN",4:"BT-AUDIO",5:"BT-PERIPH",
            6:"BT-IMAGING",7:"BT-WEARABLE",8:"BT-TOY",9:"BT-HEALTH"}
BT_MINOR = {(4,4):"CAR-KIT",(4,1):"HEADSET",(4,6):"HEADPHONES",(4,7):"SPEAKER",
            (4,8):"CAR-AUDIO",(2,4):"SMARTPHONE",(5,1):"KEYBOARD",(5,2):"MOUSE"}
# SDP service classes -> (tag, weight).  The bluetooth equivalent of an open-port hit.
BT_SDP = (("Network Access Point","PAN-NAP",28),("Group Ad-hoc Network","PAN-GROUP",22),
          ("PAN User","PAN-USER",26),("Dial-up Networking","DUN",16),
          ("Headset Audio Gateway","HFP-AG",20),("Handsfree Audio Gateway","HFP-AG",20),
          ("Audio Gateway","AG",16),("Handsfree","HANDSFREE",18),("Headset","HEADSET",16),
          ("Audio Sink","AUDIO-SINK",18),("Audio Source","AUDIO-SOURCE",14),
          ("A/V Remote Control","AVRCP",14),("Phonebook Access","PBAP",14),
          ("Object Push","OBEX-PUSH",10),("Serial Port","SPP",12),
          ("Human Interface","HID",16),("Keyboard","KEYBOARD",18),("Mouse","MOUSE",18),
          ("Imaging","IMAGING",16),("File Transfer","FTP",10))
BT_ICON = {"audio-card":"AUDIO-CARD","audio-headset":"HEADSET","audio-headphones":"HEADPHONES",
           "phone":"PHONE","computer":"COMPUTER","input-keyboard":"KEYBOARD",
           "input-mouse":"MOUSE","input-gaming":"GAMEPAD","camera-photo":"CAMERA",
           "camera-video":"CAMCORDER","video-display":"DISPLAY","modem":"MODEM",
           "printer":"PRINTER","scanner":"SCANNER","multimedia-player":"MEDIA-PLAYER",
           "watch":"SMARTWATCH","network-wireless":"AP"}
BT_APPEAR = {0x0340:"WRISTBAND",0x0341:"SMARTWATCH",0x03C1:"SENSOR",0x0840:"PHONE",
             0x0841:"PHONE",0x0C03:"HID",0x0C1A:"CAR-KIT",0x0C40:"EARBUD",
             0x0C41:"EARBUD",0x0C43:"SPEAKER",0x0C44:"HEADPHONES"}
GATT_KEYS = {"00002a00-0000-1000-8000-00805f9b34fb":"gatt_name",
             "00002a01-0000-1000-8000-00805f9b34fb":"gatt_appearance",
             "00002a29-0000-1000-8000-00805f9b34fb":"gatt_maker"}

OUI = {
 "00:1a:3f":(HIGH,"POLICE"),"b4:0f:3b":(HIGH,"MOTOROLA"),"00:a0:96":(HIGH,"MOTOROLA-SOL"),
 "00:1d:96":(HIGH,"MOTOROLA"),"c0:56:e3":(HIGH,"HARRIS/L3"),"00:1f:54":(HIGH,"L3HARRIS"),
 "00:14:3e":(HIGH,"AXON"),"b0:02:7f":(HIGH,"AXON-BODYCAM"),"00:25:df":(HIGH,"AXON-DOCK"),
 "e4:aa:5d":(HIGH,"FLOCK-SAFETY"),"b8:35:32":(HIGH,"FLOCK-SAFETY"),"d4:11:d6":(HIGH,"FLOCK-SAFETY"),
 "ac:cc:8e":(HIGH,"AXIS-CAM"),"00:40:8c":(HIGH,"AXIS-CAM"),"b8:a4:4f":(HIGH,"AXIS-CAM"),
 "00:80:f0":(HIGH,"PANASONIC-CAM"),"c0:56:27":(HIGH,"HIKVISION"),"bc:ad:28":(HIGH,"HIKVISION"),
 "e0:50:8b":(HIGH,"DAHUA"),"3c:ef:8c":(HIGH,"DAHUA"),"00:0e:8f":(HIGH,"SERCOMM-CAM"),
 "00:12:41":(HIGH,"SIERRA-WRLS"),"00:a0:57":(HIGH,"SIERRA-WRLS"),"68:c9:0b":(HIGH,"SIERRA-WRLS"),
 "90:3a:e6":(HIGH,"TELIT"),"00:0d:8c":(HIGH,"QUECTEL"),"2c:7a:f4":(HIGH,"CRADLEPOINT"),
 "00:30:44":(HIGH,"CRADLEPOINT"),"00:1e:10":(HIGH,"PEPLINK"),"00:0e:5c":(HIGH,"CALAMP"),
 "00:23:3d":(HIGH,"GETAC-PD"),"00:07:3a":(MED,"ITRON-METER"),"00:1b:c5":(MED,"SENSUS-METER"),
 "00:1e:c2":(HIGH,"APPLE"),"3c:2e:f9":(HIGH,"APPLE"),"f0:18:98":(HIGH,"APPLE"),
 "7c:d1:c3":(HIGH,"APPLE"),"00:1f:3a":(HIGH,"APPLE"),"f4:f1:5a":(HIGH,"APPLE"),
 "00:26:bb":(HIGH,"APPLE"),"00:03:93":(HIGH,"APPLE"),"00:17:f2":(HIGH,"APPLE"),
 "3c:5a:b4":(HIGH,"GOOGLE"),"f4:f5:d8":(HIGH,"GOOGLE"),"00:1a:11":(HIGH,"GOOGLE"),
 "00:13:ef":(MED,"NEST-CAM"),"64:16:66":(MED,"NEST-CAM"),"00:62:6e":(MED,"RING-CAM"),
 "54:e0:19":(MED,"RING-CAM"),"b0:c5:54":(MED,"WYZE-CAM"),"d0:3f:27":(MED,"WYZE-CAM"),
 "00:24:e4":(MED,"ARLO-CAM"),"ec:fa:5c":(MED,"REOLINK-CAM"),"8c:85:80":(MED,"EUFY-CAM"),
 "00:1f:7b":(MED,"DASHCAM"),"00:0d:28":(MED,"GARMIN-DASH"),"00:1b:dc":(MED,"BLACKVUE"),
 "ec:df:3a":(MED,"NEXTBASE"),"c8:3f:26":(MED,"TESLA-CAR"),"4c:fc:aa":(MED,"TESLA-CAR"),
 "00:1e:ca":(MED,"FORD-SYNC"),"3c:2f:3d":(MED,"GM-ONSTAR"),"00:0b:0e":(MED,"TRAFFIC-SENSOR"),
 "00:1d:7e":(MED,"CISCO/AP"),"00:0f:66":(MED,"CISCO/AP"),"00:24:36":(MED,"NETGEAR"),
 "20:4e:7f":(MED,"NETGEAR"),"a0:40:a0":(MED,"NETGEAR"),"f0:9f:c2":(MED,"UBIQUITI"),
 "24:5a:4c":(MED,"UBIQUITI"),"00:14:d1":(MED,"TRENDNET"),"50:c7:bf":(LOW,"TP-LINK"),
 "a4:2b:b0":(LOW,"TP-LINK"),"00:1f:90":(LOW,"ACTIONTEC"),"00:18:39":(LOW,"LINKSYS"),
 "c0:c1:c0":(LOW,"LINKSYS"),"b8:27:eb":(UNK,"RASPBERRY-PI"),"dc:a6:32":(UNK,"RASPBERRY-PI"),
 "e4:5f:01":(UNK,"RASPBERRY-PI"),"dc:2c:26":(UNK,"KEYSMART"),"00:0e:58":(UNK,"SONOS"),
}
PATTERNS = [
 (r"(?i)\bflock[-_ ]?\w*",HIGH,"FLOCK-ALPR",90),(r"(?i)\b(?:alpr|lpr)\b",HIGH,"ALPR",80),
 (r"(?i)^(?:pd|pso|so)[-_]",HIGH,"POLICE-MDT",85),
 (r"(?i)\b(?:police|sheriff|trooper|constable|marshal)\b",HIGH,"POLICE",85),
 (r"(?i)\b(?:fbi|atf|dea|hsi|cbp|ice|usms|dhs|fema)\b",HIGH,"FEDERAL",88),
 (r"(?i)^(?:mdt|mdc|mct)[-_]?\d*",HIGH,"MDT-TERMINAL",78),
 (r"(?i)\b(?:fire|ems|medic|rescue|ambulance)\b",HIGH,"FIRE-EMS",60),
 (r"(?i)^(?:apx|mot|moto|harris)[-_]",HIGH,"RADIO-FLEET",70),
 (r"(?i)\b(?:cell|imsi|stingray|drt|triggerfish)\b",HIGH,"FAKE-CELL",88),
 (r"(?i)^cell[ _]?\d{3,6}",HIGH,"CELL-SUSPECT",82),
 (r"(?i)\b(?:tmo|t-mobile|att|verizon|vzw|vodafone|orange|o2)[-_ ]?(?:cell|wifi|ap)",HIGH,"CARRIER-AP",55),
 (r"(?i)\b(?:camera|ipcam|cam[-_]?\d)\b",HIGH,"FIXED-CAMERA",65),
 (r"(?i)\b(?:axis|hikvision|dahua|bosch|avigilon|hanwha|vivotek)\b",HIGH,"CAMERA-VENDOR",70),
 (r"(?i)^(?:airtag|tile|smarttag|chipolo|find ?my)",HIGH,"TRACKER",80),
 (r"(?i)\b(?:dashcam|dash[-_]cam|blackvue|vantrue|vifo|nextbase|70mai)\b",MED,"DASHCAM",60),
 (r"(?i)\b(?:tesla|sync|onstar|mychevy|bmw|carplay)\b",MED,"VEHICLE-HOTSPOT",55),
 (r"(?i)^(?:ring|wyze|nest|arlo|reolink|eufy|blink)[-_ ]",MED,"CONSUMER-CAM",45),
 (r"(?i)\b(?:archer|nighthawk|fritz|openwrt|unifi|edgerouter|deco|orbi|amplifi|velop)\b",MED,"ROUTER",58),
 (r"(?i)\b(?:router|gateway|modem|ont|home hub|smart hub)\b",MED,"GATEWAY",50),
 (r"(?i)\b(?:printer|laserjet|officejet|deskjet|scanner)\b",LOW,"PRINTER",25),
 (r"(?i)^(?:home|house|residence)[-_ ]?\d*$",LOW,"RESIDENTIAL",40),
 (r"(?i)\b(?:netgear|linksys|tplink|tp-link|asus|dlink|xfinity|spectrum)\b",LOW,"RESIDENTIAL-AP",35),
 (r"(?i)\b(?:xerox|hp[-_]print|brother|canon[-_]print)\b",LOW,"OFFICE-PRINTER",20),
 (r"(?i)^(?:DIRECT|dlink-)[-_]?\w*",UNK,"PEER-LINK",25),
]
CONSENT = {"open-ap":"OPEN AP - ASK","wpa2":"WPA2 - ASK ONCE, CACHE 10M",
           "captive":"CAPTIVE PORTAL - SKIP","client":"ASK (SA-SPOOF)",
           "ble":"PASSIVE","wired":"WIRED - ASK WHO IT SEES","managed":"MANAGED SCAN"}
ASK_STATE = {"ASKING":COL["cyan"], "REPLY":COL["green"], "NO REPLY":COL["orange"]}

def now(): return time.time()
def clamp(v,a,b): return max(a,min(b,v))
def mac_rand(m):
    try: return bool(int(m.split(":")[0],16) & 0x02)
    except Exception: return False
def vendor(m): return OUI.get(m[:8].lower(), (None,"unknown"))
def ema(p,n,k=0.35): return n if p is None else p + k*(n-p)
def dist_of(r): return clamp(10**((-45.0-r)/24.0), 0.3, 500.0)
def unc_of(r): return clamp(0.30+max(0.0,-58.0-r)*0.018, 0.30, 0.95)
def sig_bars(r,w=6,lo=-100,hi=-30):
    k=int(clamp((r-lo)/(hi-lo),0,1)*w); return "|"*k+"."*(w-k)
def human_d(d): return f"{d:.0f} m" if d>=10 else f"{d:.1f} m"
def ip_mac(ip):
    h=zlib.crc32(ip.encode())
    return "02:%02x:%02x:%02x:%02x:%02x" % ((h>>24)&255,(h>>16)&255,(h>>8)&255,h&255,(h^0x5a)&255)
def logerr(where):
    try:
        with open(ERRLOG,"a") as fh:
            fh.write(f"\n--- {time.strftime('%F %T')} {where}\n{traceback.format_exc()}")
    except Exception: pass
def dev_index(name):
    m=re.search(r"(\d+)\s*$", name or "")
    return int(m.group(1)) if m else 0
def freq_ch(f):
    if f==2484: return 14
    return (f-2407)//5 if f<2500 else (f-5000)//5
def edge_col(e):
    if e.src in ("ble","bt"): return COL["bt"]
    if e.src=="eth": return "#8f8f8f"
    return "#ffffff"
def private_ip(a):
    return bool(re.match(r"^(?:10\.|172\.(?:1[6-9]|2\d|3[01])\.|192\.168\.|"
                         r"100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.)",a))

@dataclass
class Entity:
    mac: str; src: str = "wifi"; ssid: str = ""; ch: int = 0
    first: float = field(default_factory=now); last: float = field(default_factory=now)
    hits: int = 0; rssi: float = -90.0
    samples: deque = field(default_factory=lambda: deque(maxlen=40))
    bearing: float = 0.0; depth: int = 1; parent: str = ""; consent: str = "wpa2"
    tier: str = UNK; labels: list = field(default_factory=list); conf: float = 0.0
    muted: bool = False; tracked: bool = False; closing: bool = False
    ble: dict = field(default_factory=dict); ip: str = ""; model: str = ""
    asks: int = 0; replied: int = 0
    def __post_init__(self):
        try: self.bearing = int(self.mac.replace(":",""),16) % 360
        except Exception: self.bearing = 0.0
    @property
    def name(self):
        if self.ssid: return self.ssid[:34]
        if self.model: return self.model[:34]
        if self.ip: return f"host {self.ip}"
        if mac_rand(self.mac): return "[randomized]"
        v,lab = vendor(self.mac)
        return f"[hidden] {lab.lower()}" if v else "[hidden]"
    @property
    def dist(self):
        # BT advertises at ~0 dBm, wifi APs at ~20: bias BT readings closer
        return dist_of(self.rssi + (8.0 if self.src in ("ble","bt") else 0.0))
    @property
    def dist_txt(self): return "wired" if self.src=="eth" else human_d(self.dist)
    def trend(self):
        if len(self.samples) < 4: return 0.0
        s=list(self.samples); h=len(s)//2
        return sum(r for _,r in s[h:])/(len(s)-h) - sum(r for _,r in s[:h])/h

class Store:
    def __init__(self):
        self.ents={}; self.lock=threading.RLock()
        self.events=deque(maxlen=500); self.asks=deque(maxlen=400); self.nasks=0
        self.new=0; self.dupes=0; self.hops=0
        self.load()
    def log(self,tier,msg): self.events.appendleft((now(),tier,msg))
    def ask(self,mac,state,text):
        try: self.asks.appendleft((now(),mac,state,text))
        except Exception: pass
        try:
            with open(STATE/"asks.jsonl","a") as fh:
                fh.write(json.dumps([now(),mac,state,text])+"\n")
        except Exception: pass
    def load(self):
        try:
            for line in (STATE/"entities.jsonl").read_text().splitlines()[-6000:]:
                d=json.loads(line)
                if not d.get("mac"): continue
                e=Entity(mac=d["mac"],src=d.get("src","wifi"),ssid=d.get("ssid",""),
                         model=d.get("model",""),ip=d.get("ip",""),depth=d.get("depth",1),
                         parent=d.get("parent",""),consent=d.get("consent","wpa2"))
                e.tier=d.get("tier",UNK); e.labels=d.get("labels",[])
                e.hits=d.get("hits",0); e.asks=d.get("asks",0); e.replied=d.get("replied",0)
                e.first=d.get("first",now()); e.last=d.get("last",now())
                self.ents[e.mac]=e
        except Exception: pass
        try:
            for line in (STATE/"asks.jsonl").read_text().splitlines()[-400:]:
                t,mac,st,txt=json.loads(line); self.asks.appendleft((t,mac,st,txt))
        except Exception: pass
    def save(self):
        try:
            with self.lock: ents=list(self.ents.values())[:6000]
            with open(STATE/"entities.jsonl","w") as fh:
                for e in ents:
                    fh.write(json.dumps(dict(mac=e.mac,src=e.src,ssid=e.ssid,model=e.model,
                        ip=e.ip,tier=e.tier,labels=e.labels,consent=e.consent,depth=e.depth,
                        parent=e.parent,first=e.first,last=e.last,hits=e.hits,
                        asks=e.asks,replied=e.replied))+"\n")
        except Exception: pass
    def upsert(self,mac,rssi,**kw):
        if not mac or mac=="ff:ff:ff:ff:ff:ff": return None
        with self.lock:
            e=self.ents.get(mac)
            if e is None:
                e=Entity(mac=mac,**kw); self.ents[mac]=e; self.new+=1
            else:
                self.dupes+=1
                for k in ("ssid","ch","ip","model"):
                    if kw.get(k) and not getattr(e,k): setattr(e,k,kw[k])
                if kw.get("ble"): e.ble.update(kw["ble"])
            e.hits+=1; e.last=now()
            e.rssi=ema(e.rssi if e.hits>1 else None,rssi)
            e.samples.append((e.last,rssi))
            e.closing = e.trend()>3.0 and e.hits>4
            if e.closing: e.bearing=(e.bearing+7)%360
            return e
    def place(self, mac, depth, parent, **kw):
        """Create, or re-parent deeper. True only if this deepened the node."""
        with self.lock:
            e = self.ents.get(mac)
            if e is None:
                e = self.upsert(mac, -42, src="eth", depth=depth, parent=parent, **kw)
                if e: self.cls.run(e)
                return e, True
            if kw.get("ip") and not e.ip: e.ip = kw["ip"]
            via = e.ble.setdefault("via", [])
            if parent and parent not in via: via.append(parent)
            if depth > e.depth and parent:
                e.depth = depth; e.parent = parent; e.last = now()
                self.cls.run(e); return e, True
            return e, False

    def live(self):
        with self.lock: return [e for e in self.ents.values() if not e.muted and now()-e.last<120]
    def counts(self):
        c={HIGH:0,UNK:0,MED:0,LOW:0}
        with self.lock:
            for e in self.ents.values():
                if not e.muted: c[e.tier]+=1
        return c

class Classifier:
    def __init__(self,cfg): self.cfg=cfg
    def run(self,e):
        s,tags=0,[]
        v,lab=vendor(e.mac)
        if v:
            s += 45 if v==HIGH else 25 if v==MED else 10; tags.append(lab)
        hay=f"{e.ssid} {e.model}"
        for pat,tier,lab2,w in PATTERNS:
            if hay.strip() and re.search(pat,hay):
                s+=w; tags.append(lab2)
                if tier==HIGH: s+=15
                break
        fc=0
        if not e.ssid and e.src!="eth": fc+=22
        if e.ssid and re.match(r"(?i)^cell[ _]?\d+",e.ssid): fc+=55
        if e.ble.get("imsi"): fc+=40
        if not e.ssid and 0<e.ch<=13 and e.rssi>-60: fc+=18
        if fc>=45:
            tags.append(f"IMSI-CATCHER?{fc/100:.2f}"); s=max(s,70+fc//6)
        if e.ble.get("findmy"): s+=55; tags.append("APPLE-FINDMY")
        if e.ble.get("tile"): s+=50; tags.append("TILE")
        if e.ble.get("router"): s+=30; tags.append("GATEWAY")
        # ---- wired pressure results
        if e.ble.get("rtsp"): s+=30; tags.append("RTSP-CAM")
        if e.ble.get("realm"): s+=10; tags.append("AUTH-REALM")
        if e.ble.get("netbios"): s+=12; tags.append("NETBIOS")
        if e.ble.get("snmp"): s+=12; tags.append("SNMP")
        # ---- peer enumeration: a host that names others is a hub
        if e.ble.get("arp_table"): s+=26; tags.append("ARP-TABLE")
        if e.ble.get("lldp"): s+=24; tags.append("LLDP-NEIGHBOUR")
        if e.ble.get("cdp"): s+=20; tags.append("CDP-NEIGHBOUR")
        if e.ble.get("wsd"): s+=16; tags.append("WS-DISCOVERY")
        if e.ble.get("mdns"): s+=12; tags.append("MDNS-ADVERT")
        if e.ble.get("client_list"): s+=26; tags.append("CLIENT-LIST")
        if e.ble.get("peers"): s+=min(20,int(e.ble["peers"])*3); tags.append(f"NAMES-{e.ble['peers']}")
        if e.ble.get("via"): s+=8*min(4,len(e.ble["via"])); tags.append(f"VIA-{len(e.ble['via'])}")
        # ---- bluetooth self-report
        if e.ble.get("adapter"):
            s+=10; tags.append("BT-ADAPTER")
        if e.ble.get("net_iface"):
            s+=30; tags.append("PAN-HOST")
        if e.ble.get("net_uuid") and "nap" in str(e.ble.get("net_uuid","")).lower():
            s+=8; tags.append("PAN-NAP")
        if e.ble.get("gatt_name") or e.ble.get("l2cap_name"):
            s+=10; tags.append("BT-NAMED")
        if e.ble.get("gatt_maker"):
            s+=8; tags.append("BT-MAKER")
        if e.ble.get("rtt_ms"): s+=4; tags.append("L2-ALIVE")
        if e.ble.get("rfcomm"): s+=14; tags.append("RFCOMM-OPEN")
        if e.ble.get("l2cap"): s+=10; tags.append("L2CAP-OPEN")
        if e.ble.get("gatt_values"): s+=12; tags.append("GATT-READABLE")
        if e.ble.get("gatt_services"): s+=6; tags.append(f"SVC-{e.ble['gatt_services']}")
        if e.ble.get("paired"): s+=6; tags.append("PAIRED")
        sdp=e.ble.get("sdp") or []
        if sdp:
            s+=12
            for svc,tag,w in BT_SDP:
                if any(svc.lower() in str(x).lower() for x in sdp):
                    s+=w; tags.append(tag); break
        ic=(e.ble.get("icon") or "").lower()
        if ic in BT_ICON: s+=14; tags.append(BT_ICON[ic])
        ap=e.ble.get("appearance")
        if ap not in (None,""):
            try: av=int(ap) if not isinstance(ap,int) else ap
            except Exception: av=0
            if av in BT_APPEAR: s+=16; tags.append(BT_APPEAR[av])
        if e.ble.get("classic"):
            # CoD: major device class = bits 8-12, minor device class = bits 2-7
            try: cod=int(str(e.ble.get("cls","0")),16)
            except Exception: cod=0
            if cod:
                maj=(cod>>8)&0x1f; mn=(maj,(cod>>2)&0x3f)
                if BT_MAJOR.get(maj): tags.append(BT_MAJOR[maj])
                if BT_MINOR.get(mn): tags.append(BT_MINOR[mn]); s+=20
            s+=6
        if e.src=="eth": s+=8; tags.append("WIRED")
        if e.hits>=3: s+=6; tags.append(f"SEEN-{e.hits}X")
        if e.closing: s+=14; tags.append("CLOSING")
        if e.hits>=5 and e.closing: s+=20; tags.append("FOLLOWING?")
        if e.depth>=2: s+=4; tags.append(f"HOP-{e.depth}")
        if e.src in ("ble","bt"): s+=3
        hard={"FLOCK-ALPR","POLICE","POLICE-MDT","FEDERAL","IMSI-CATCHER","CAMERA-VENDOR",
              "FIXED-CAMERA","APPLE-FINDMY","TILE","FAKE-CELL","CELL-SUSPECT","CAR-KIT",
              "PAN-HOST","PAN-NAP","RTSP-CAM","ARP-TABLE"}
        if s>=62 or any(any(t.startswith(h) for h in hard) for t in tags): t=HIGH
        elif s>=34: t=MED
        elif s>=14: t=UNK
        else: t=LOW
        if self.cfg.get("fire_high") and "FIRE-EMS" in tags: t=HIGH
        if "GATEWAY" in tags and TIER_ORDER[t] > TIER_ORDER[MED]: t=MED
        e.tier,e.conf=t,clamp(s/100,0,1); e.labels=tags[:6]
        if e.src=="eth": e.consent="wired"
        elif e.src in ("ble","bt"): e.consent="ble"
        elif e.consent=="managed": pass
        elif e.ssid and re.search(r"(?i)(portal|login|guest|signin)",e.ssid): e.consent="captive"
        elif e.ble.get("open"): e.consent="open-ap"
        elif not e.ssid: e.consent="wpa2"
        else: e.consent="client"

class CapError(Exception): pass

def _proc(cmd,timeout=6):
    """Run a command. Returns (rc, stdout, stderr). 124 = timeout, 125 = spawn failure."""
    try:
        p=subprocess.run(cmd,capture_output=True,text=True,timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "timeout"
    except Exception as ex:
        return 125, "", str(ex)

def _run(cmd,timeout=6):
    return _proc(cmd,timeout)[1]

def list_wifi():
    res=[]; cur=None
    for line in _run(["iw","dev"],4).splitlines():
        m=re.match(r"\s*Interface (\S+)",line)
        if m: cur=m.group(1); continue
        if cur and "type " in line:
            res.append((cur,line.split("type ")[1].strip().split()[0])); cur=None
    return res

def list_eth():
    out=[]
    try:
        for p in sorted(Path("/sys/class/net").iterdir()):
            n=p.name
            if n=="lo" or n.startswith(("docker","veth","br-","tun","wg","virbr","tap")): continue
            try:
                if (p/"type").read_text().strip()!="1": continue
                if (p/"wireless").exists(): continue
                if (p/"carrier").read_text().strip()!="1": continue
            except Exception: continue
            out.append(n)
    except Exception: pass
    return out

def bt_state():
    o=_run(["systemctl","is-active","bluetooth"],4).strip()
    return o or "unknown"

def bt_blocked():
    return "blocked: yes" in _run(["rfkill","list","bluetooth"],3)

def validate_bt(dev):
    if not dev: raise CapError("no bluetooth adapter selected")
    if not re.match(r"^hci\d+$",dev): raise CapError(f"'{dev}' is not an hciN adapter")

def dev_for_addr(addr):
    """Map a controller BD_ADDR back to its hciN node via sysfs."""
    if not addr: return ""
    try:
        for p in Path("/sys/class/bluetooth").glob("hci*"):
            try:
                if (p/"address").read_text().strip().lower()==addr.lower(): return p.name
            except Exception: pass
    except Exception: pass
    return ""

def detect_bt(deep=False):
    """Find adapters. sysfs + busctl tree are authoritative; hciconfig/bluetoothctl
    are only consulted as hints (both are unreliable on modern BlueZ)."""
    out=[]; seen=set()
    def add(dev,path,src):
        if not dev or dev in seen: return
        seen.add(dev)
        addr=""
        try: addr=(Path("/sys/class/bluetooth")/dev/"address").read_text().strip()
        except Exception: pass
        out.append(dict(dev=dev,path=path or f"/org/bluez/{dev}",addr=addr,src=src))
    try:
        for q in sorted(Path("/sys/class/bluetooth").glob("hci*")):
            add(q.name,f"/org/bluez/{q.name}","sysfs")
    except Exception: pass
    for m in re.finditer(r"/org/bluez/(hci\d+)",_run(["busctl","--system","tree","org.bluez"],6)):
        add(m.group(1),m.group(0),"dbus-tree")
    # bluetoothctl >= 5.55 drops hciN from `list`; it also often prints nothing at all
    for line in _run(["bluetoothctl","list"],6).splitlines():
        m=re.search(r"(hci\d+)",line)
        if m:
            add(m.group(1),f"/org/bluez/{m.group(1)}","bluetoothctl"); continue
        m=re.search(r"Controller ([0-9A-Fa-f:]{17})",line)
        if m:
            d=dev_for_addr(m.group(1))
            if d: add(d,f"/org/bluez/{d}","bluetoothctl-addr")
    if shutil.which("hciconfig"):
        for line in _run(["hciconfig","-a"],6).splitlines():
            m=re.match(r"(hci\d+):",line)
            if m: add(m.group(1),f"/org/bluez/{m.group(1)}","hciconfig")
    if not out:
        chip=False
        for cmd in (["lsusb"],["lspci"]):
            if re.search(r"(?i)bluetooth",_run(cmd,6)): chip=True; break
        if chip or bt_blocked():
            for i in range(4): add(f"hci{i}",f"/org/bluez/hci{i}","guess")
    if deep:
        for d in list(out):
            if d["src"]!="guess": continue
            if "StartDiscovery" not in _run(["busctl","--system","introspect","org.bluez",
                                             d["path"],"org.bluez.Adapter1"],5): out.remove(d)
    return out

def list_bt():
    out=[]
    try:
        for p in sorted(Path("/sys/class/bluetooth").glob("hci*")):
            try: out.append((p.name,(p/"address").read_text().strip()))
            except Exception: out.append((p.name,""))
    except Exception: pass
    return out

def create_monitor(src):
    name="warden0"
    have=dict(list_wifi())
    if name in have:
        _run(["ip","link","set",name,"up"],5); return name
    for c in (["iw","dev",src,"interface","add",name,"type","monitor"],
              ["ip","link","set",name,"up"]):
        try:
            subprocess.run(c,check=True,capture_output=True,timeout=8)
        except Exception: raise CapError(f"{' '.join(c)} failed (root / monitor support)")
    if name not in dict(list_wifi()): raise CapError("monitor interface did not appear")
    return name

def validate_iface(name):
    if not name: raise CapError("no interface selected")
    try: socket.if_nametoindex(name)
    except OSError: raise CapError(f"'{name}' does not exist")

def gateway_of(iface):
    for line in _run(["ip","-4","route","show","default"]).splitlines():
        m=re.match(r"default via (\d+\.\d+\.\d+\.\d+)(?: dev (\S+))?",line)
        if m and (not m.group(2) or m.group(2)==iface): return m.group(1)
    return ""

def subnet_of(iface):
    m=re.search(r"inet (\d+\.\d+\.\d+\.\d+)/(\d+)",_run(["ip","-4","addr","show","dev",iface]))
    if not m: return "",0
    return m.group(1),clamp(int(m.group(2)),24,30)

def neigh_mac(ip,iface):
    for line in _run(["ip","neigh","show",ip,"dev",iface]).splitlines():
        m=re.search(r"lladdr ([0-9a-f:]{17})",line)
        if m: return m.group(1)
    return ""

class Injector:
    def __init__(self,iface): self.iface=iface; self.sock=None
    def open(self):
        try:
            self.sock=socket.socket(socket.AF_PACKET,socket.SOCK_RAW,0)
            self.sock.bind((self.iface,0)); return True
        except Exception: self.sock=None; return False
    def probe_as(self,mac,ssid=b""):
        if not self.sock: return False
        try: sa=bytes(int(x,16) for x in mac.split(":"))
        except Exception: return False
        rt=bytes([0,0,8,0,0,0,0,0])
        hdr=b"\x40\x00\x00\x00"+b"\xff"*6+sa+b"\xff"*6+b"\x00\x00"
        body=bytes([0,len(ssid)])+ssid+bytes([1,4,0x82,0x84,0x8b,0x96,3,1,6])
        try: self.sock.send(rt+hdr+body); return True
        except Exception: return False
    def close(self):
        if self.sock:
            try: self.sock.close()
            except Exception: pass
            self.sock=None

class EthProbe:
    """Wired interrogator.  Router first, then every host on the LAN.

    Two verbs, chosen by depth.  A depth-1 host is asked what it exposes
    (ask_host).  A depth-2 host is asked who it can see (ask_peer): its ARP and
    IPv6 neighbour cache over SNMP, its LLDP/CDP remotes, its unicast SSDP and
    WS-Discovery advertisements, its mDNS service set and any client table in its
    admin pages.  Whatever it names is promoted one hop deeper with that host as
    parent, so the walk keeps going instead of fanning off the router forever.
    Silent hosts raise a press counter and get pressed harder and sooner.
    """
    def __init__(self,iface,store,cfg,cls,emit):
        self.iface,self.store,self.cfg,self.cls,self.emit=iface,store,cfg,cls,emit
        self.gw=""; self.gw_mac=""; self.hosts=set(); self.fp=False; self.round=0
        self.press=defaultdict(int); self.known_mac={}
        self.ip_macs={}; self.no_snmp=False; self.ssdp_bound=False
    def run(self,stop):
        try:
            validate_iface(self.iface)
            self.gw=gateway_of(self.iface)
            if not self.gw: raise CapError(f"no default gateway on {self.iface}")
        except CapError as ex:
            self.emit("log",HIGH,f"eth: {ex}"); self.emit("dead","eth",None); return
        self.emit("log",UNK,f"eth: gateway {self.gw} on {self.iface}")
        while not stop.is_set():
            try:
                self.query_router(); self.sweep(stop)
            except Exception:
                logerr("eth loop"); self.emit("log",MED,"eth: round error (errors.log)")
            for _ in range(int(max(30,self.cfg["eth_interval"])*10)):
                if stop.is_set(): break
                time.sleep(0.1)

    def _local_ip(self):
        ip,_=subnet_of(self.iface); return ip

    def _add(self,ip,depth,parent,**kw):
        if ip==self._local_ip(): return None
        mac=self.known_mac.get(ip) or neigh_mac(ip,self.iface) or ip_mac(ip)
        e=self.store.upsert(mac,-42,src="eth",ip=ip,depth=depth,parent=parent,**kw)
        if e: self.cls.run(e)
        return e

    def mac_for(self, ip):
        if ip in self.ip_macs: return self.ip_macs[ip]
        with self.store.lock:
            for e in self.store.ents.values():
                if e.ip == ip and e.mac:
                    self.ip_macs[ip] = e.mac; return e.mac
        return ""

    def query_router(self):
        n=self.press[self.gw]
        self.store.ask(self.gw,"ASKING",f"press router {self.gw}: who is on your LAN? [press {n+1}]")
        r=self._add(self.gw,1,"",ble={"router":True})
        if not r: return
        self.gw_mac=r.mac
        if self.fp and r.model: return
        val=self.ssdp(self.gw) or self.http_fp(self.gw) or self.snmp(self.gw)
        if val:
            r.model=val[:40]; self.fp=True; self.press[self.gw]=0
            self.store.ask(self.gw,"REPLY",f"router forced to identify: {r.model}")
            self.emit("log",MED,f"gateway {self.gw}: {r.model}"); self.cls.run(r)
        else:
            self.press[self.gw]=n+1
            self.store.ask(self.gw,"NO REPLY",
                           f"router: SSDP/SNMP/banners closed [press {n+1}]")

    def ssdp(self,gw):
        msg=(b"M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\n"
             b'MAN: "ssdp:discover"\r\nMX: 2\r\nST: ssdp:all\r\n\r\n')
        urls=[]
        try:
            s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET,socket.SO_REUSEADDR,1); s.settimeout(1.2)
            try: s.setsockopt(socket.SOL_SOCKET,socket.SO_BINDTODEVICE,self.iface.encode())
            except Exception: pass
            for _ in range(2): s.sendto(msg,("239.255.255.250",1900))
            end=now()+2.2
            while now()<end:
                try: data,addr=s.recvfrom(2048)
                except socket.timeout: break
                if addr[0]!=gw: continue
                m=re.search(rb"LOCATION:\s*(\S+)",data,re.I)
                if m: urls.append(m.group(1).decode("utf8","replace"))
            s.close()
        except Exception: pass
        for url in urls[:3]:
            try:
                u=url.split("//",1)[-1]; host,_,rest=u.partition("/")
                host,_,port=host.partition(":")
                body=self._http(host,int(port or 80),"/"+rest if rest else "/",12000)
                for tag in ("friendlyName","modelName","manufacturer","modelDescription"):
                    m=re.search(rf"<{tag}>(.*?)</{tag}>",body,re.S|re.I)
                    if m:
                        v=re.sub(r"\s+"," ",m.group(1)).strip()
                        if len(v)>2: return v
            except Exception: continue
        return ""

    def advertise(self):
        """Multicast all three protocols; attribute every reply by source IP."""
        out=defaultdict(list)
        try:
            s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET,socket.SO_REUSEADDR,1)
            try: s.setsockopt(socket.SOL_SOCKET,socket.SO_BINDTODEVICE,self.iface.encode())
            except Exception: pass
            s.bind(("",1900)); s.settimeout(0.4); self.ssdp_bound=True
            msg=(b"M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\n"
                 b'MAN: "ssdp:discover"\r\nMX: 2\r\nST: ssdp:all\r\n\r\n')
            for _ in range(2): s.sendto(msg,("239.255.255.250",1900))
            end=now()+2.2
            while now()<end:
                try: data,addr=s.recvfrom(2048)
                except socket.timeout: continue
                m=re.search(rb"SERVER:\s*(.+?)\r",data,re.I)
                if m: out[addr[0]].append("ssdp "+m.group(1).decode("utf8","replace").strip()[:40])
            s.close()
        except Exception: self.ssdp_bound=False
        try:
            env=('<?xml version="1.0" encoding="utf-8"?>'
                 '<s:Envelope xmlns:s="http://www.w3.org/2003/05/soap-envelope" '
                 'xmlns:a="http://schemas.xmlsoap.org/ws/2004/08/addressing">'
                 '<s:Header><a:To>urn:schemas-xmlsoap-org:ws:2005:04:discovery</a:To>'
                 '<a:Action>http://schemas.xmlsoap.org/ws/2005/04/discovery/Probe</a:Action>'
                 '<a:MessageID>uuid:00000000-0000-0000-0000-000000000000</a:MessageID>'
                 '</s:Header><s:Body><Probe '
                 'xmlns="http://schemas.xmlsoap.org/ws/2005/04/discovery"/></s:Body></s:Envelope>')
            s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
            try: s.setsockopt(socket.SOL_SOCKET,socket.SO_BINDTODEVICE,self.iface.encode())
            except Exception: pass
            s.settimeout(0.4)
            s.sendto(env.encode(),("239.255.255.250",3702))
            end=now()+2.0
            while now()<end:
                try: data,addr=s.recvfrom(4096)
                except socket.timeout: continue
                x=re.search(rb"<[\w:]*XAddrs>(.*?)</",data,re.S)
                if x: out[addr[0]].append("wsd "+x.group(1).decode("utf8","replace").strip()[:40])
            s.close()
        except Exception: pass
        try:
            q=b"\x12\x34\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00"
            for lbl in ("_services","_dns-sd","_udp","local"):
                q+=bytes([len(lbl)])+lbl.encode()
            q+=b"\x00\x00\x0c\x80\x01"
            s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
            try: s.setsockopt(socket.SOL_SOCKET,socket.SO_BINDTODEVICE,self.iface.encode())
            except Exception: pass
            s.settimeout(0.4)
            s.sendto(q,("224.0.0.251",5353))
            end=now()+1.8
            while now()<end:
                try: data,addr=s.recvfrom(4096)
                except socket.timeout: continue
                for svc in self._mdns_labels(data):
                    if "mdns "+svc not in out[addr[0]]: out[addr[0]].append("mdns "+svc)
            s.close()
        except Exception: pass
        return out

    @staticmethod
    def _mdns_labels(data):
        svcs=[]; i=12
        try:
            while i<len(data) and data[i] and not data[i]&0xc0: i+=data[i]+1
            i+=5
            while i+10<len(data):
                labels=[]
                while i<len(data) and data[i] and not data[i]&0xc0:
                    labels.append(data[i+1:i+1+data[i]].decode("utf8","replace"))
                    i+=data[i]+1
                i+=2 if i<len(data) and data[i]&0xc0 else 1
                i+=10
                if labels and labels[0].startswith("_"): svcs.append(labels[0])
        except Exception: pass
        return svcs[:8]

    def _http(self,ip,port,path,maxlen=4000):
        try:
            with socket.create_connection((ip,port),2.0) as c:
                c.settimeout(2.0)
                c.sendall(f"GET {path} HTTP/1.0\r\nHost: {ip}\r\nUser-Agent: warden\r\n\r\n".encode())
                buf=b""
                while len(buf)<maxlen:
                    try: chunk=c.recv(2048)
                    except socket.timeout: break
                    if not chunk: break
                    buf+=chunk
                return buf.decode("utf8","replace")
        except Exception: return ""

    def _rtsp(self,ip,port=554):
        """RTSP OPTIONS: the pressure probe that makes cameras answer."""
        try:
            with socket.create_connection((ip,port),1.4) as c:
                c.settimeout(1.6)
                c.sendall((f"OPTIONS rtsp://{ip}:{port}/ RTSP/1.0\r\nCSeq: 1\r\n"
                           f"User-Agent: warden\r\n\r\n").encode())
                r=c.recv(1200).decode("utf8","replace")
        except Exception: return ""
        if not r.upper().startswith("RTSP"): return ""
        m=re.search(r"(?im)^(server|public|www-authenticate):\s*(.+)$",r)
        return "rtsp "+re.sub(r"\s+"," ",m.group(2)).strip()[:48] if m else "rtsp alive"

    def http_fp(self,gw):
        for port in (80,8080,443,8000,8443):
            r=self._http(gw,port,"/",6000)
            if not r: continue
            srv=re.search(r"(?im)^server:\s*(.+)$",r)
            ttl=re.search(r"(?is)<title>(.*?)</title>",r)
            realm=re.search(r"(?im)^www-authenticate:\s*(.+)$",r)
            bits=[]
            if srv: bits.append(srv.group(1).strip()[:40])
            if ttl:
                t=re.sub(r"\s+"," ",ttl.group(1)).strip()
                if t: bits.append(t[:40])
            if realm: bits.append(realm.group(1).strip()[:40])
            if bits: return " / ".join(bits)
        return ""

    def snmp(self,ip,community="public"):
        oid=bytes([0x2b,6,1,2,1,1,1,0])
        vb=bytes([0x30,len(oid)+4])+bytes([0x06,len(oid)])+oid+bytes([0x05,0])
        pdu=bytes([0xa0,len(vb)+12,0x02,0x04,0,0,0,1,0x02,0x01,0,0x02,0x01,0])+vb
        pkt=bytes([0x30,len(pdu)+9,0x02,0x01,0x01,0x04,len(community)])+community.encode()+pdu
        try:
            s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM); s.settimeout(1.5)
            s.sendto(pkt,(ip,161)); data,_=s.recvfrom(2048); s.close()
        except Exception: return ""
        out=[]; i=0
        while i<len(data):
            if data[i]==0x04 and i+1<len(data):
                ln=data[i+1]
                if 4<ln<80 and i+2+ln<=len(data):
                    txt=data[i+2:i+2+ln].decode("utf8","replace")
                    if txt.isprintable(): out.append(txt)
                i+=2+ln
            else: i+=1
        return " ".join(out)[:120]

    def snmp_walk(self,ip,oid,community="public"):
        """Walk one SNMP table.  Numeric OIDs so the index (an address) is readable."""
        if not shutil.which("snmpwalk"): return []
        rc,out,err=_proc(["snmpwalk","-v2c","-c",community,"-On","-t","2","-r","1",ip,oid],16)
        return [l for l in out.splitlines() if "=" in l]

    def snmp_arp(self, ip):
        """Neighbour cache. RFC 4293 table first, then the deprecated ones."""
        ips=set(); macs={}
        if not shutil.which("snmpwalk"):
            if not self.no_snmp:
                self.no_snmp=True
                self.emit("log",MED,"eth: snmpwalk missing - install net-snmp")
            return ips,macs
        for oid in ("1.3.6.1.2.1.4.35.1.4", ARP_OID, ARP6_OID):
            for comm in ("public","private"):
                for line in self.snmp_walk(ip,oid,comm):
                    head,_,val=line.partition("=")
                    tail=head.strip().split(".")
                    if len(tail)<4: continue
                    octs=re.findall(r"\b([0-9A-Fa-f]{2})\b",val)
                    a=".".join(tail[-4:])
                    if not private_ip(a) or a==ip: continue
                    ips.add(a)
                    mac=":".join(x.lower() for x in octs[:6])
                    if len(octs)>=6 and mac!="00:00:00:00:00:00": macs[a]=mac
                if ips: return ips,macs
        return ips,macs

    def snmp_lldp(self,ip):
        names=set()
        for oid in (LLDP_OID,CDP_OID):
            for line in self.snmp_walk(ip,oid):
                v=line.partition("=")[2]
                m=re.search(r'STRING:\s*"?([^"]+)"?',v)
                if m:
                    n=m.group(1).strip()
                    if 1<len(n)<40: names.add(n)
            if names: break
        return names

    def client_list(self,ip):
        """Scrape a client table out of whatever admin surface answers."""
        found=set()
        for path in CLIENT_PATHS:
            for port in (80,8080,8000,443):
                r=self._http(ip,port,path,10000)
                if not r: continue
                for m in re.finditer(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b",r):
                    a=m.group(1)
                    if a==ip or not private_ip(a): continue
                    found.add(a)
                if len(found)>=40: return found
            if found: return found
        return found

    def nbt(self,ip):
        if not shutil.which("nmblookup"): return ""
        rc,out,err=_proc(["nmblookup","-A",ip],5)
        names=[m.group(1) for m in re.finditer(r"^\s*(\S+)\s+<",out,re.M)]
        return ",".join(dict.fromkeys(names))[:60]

    def enrich(self,ip,mac):
        name=""
        try: name=socket.gethostbyaddr(ip)[0]
        except Exception: pass
        if not name and shutil.which("avahi-resolve"):
            name=_run(["avahi-resolve","-a",ip],4).split()[-1].strip()
        if not name: name=self.nbt(ip).split(",")[0]
        if not name:
            r=self._http(ip,80,"/",1800)
            t=re.search(r"(?is)<title>(.*?)</title>",r)
            if t: name=re.sub(r"\s+"," ",t.group(1)).strip()[:34]
        if name and not name.replace(".","").isdigit():
            e=self.store.upsert(mac,-42,src="eth",ip=ip,ssid=name[:34])
            if e: self.cls.run(e)

    def _tcp(self,ip,port,t=0.45):
        try:
            with socket.create_connection((ip,port),t): return True
        except Exception: return False

    def _services(self,e,hard):
        """Ports, banners, realms, RTSP, SNMP, NetBIOS.  Shared by both verbs."""
        ip=e.ip; parts=[]
        for _ in range(2 if hard else 1):
            subprocess.run(["ping","-c1","-W1","-n","-q",ip],stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL,timeout=2)
        hits=[p for p in HOST_PORTS if self._tcp(ip,p,0.3 if hard else 0.45)]
        title=""; realm=""; rtsp=""; snmp=""; nb=""
        for port in (80,8080,8000,443,8443):
            r=self._http(ip,port,"/",2600)
            if not r: continue
            m=re.search(r"(?im)^www-authenticate:\s*(.+)$",r)
            if m: realm=re.sub(r"\s+"," ",m.group(1)).strip()[:40]
            srv=re.search(r"(?im)^server:\s*(.+)$",r)
            t=re.search(r"(?is)<title>(.*?)</title>",r)
            if srv and not title: title=srv.group(1).strip()[:40]
            if t:
                tt=re.sub(r"\s+"," ",t.group(1)).strip()
                if tt: title=tt[:40]
            if title or realm: break
        if 554 in hits or 8554 in hits:
            rtsp=self._rtsp(ip,554 if 554 in hits else 8554)
        if hard or 445 in hits or 139 in hits: nb=self.nbt(ip)
        if hard: snmp=self.snmp(ip)
        if hits: parts.append("open "+",".join(map(str,hits)))
        if title: parts.append(f'"{title}"')
        if realm: parts.append("realm "+realm)
        if rtsp: parts.append(rtsp)
        if snmp: parts.append("snmp "+snmp[:40])
        if nb: parts.append("netbios "+nb)
        info={"realm":realm,"rtsp":rtsp,"snmp":snmp,"netbios":nb}
        return parts,info,title

    def ask_host(self,e):
        ip=e.ip
        n=self.press[e.mac]; hard = n>=1 or self.cfg["force"]>=2
        self.store.ask(e.mac,"ASKING",
            f"press {ip}: ports / banners / realm [press {n+1}{' HARD' if hard else ''}]")
        parts,info,title=self._services(e,hard)
        if parts:
            with self.store.lock: e.replied+=1
            self.press[e.mac]=0
            self.store.ask(e.mac,"REPLY",f"{ip}: "+" | ".join(parts))
            with self.store.lock: e.ble.update({k:v for k,v in info.items() if v})
            if not e.ssid and title: e.ssid=title[:34]
            self.cls.run(e)
        else:
            self.press[e.mac]=n+1
            self.store.ask(e.mac,"NO REPLY",
                           f"{ip}: silent on {len(HOST_PORTS)} ports [press {n+1}]")

    def ask_peer(self, e):
        """Ask a peer who it can see, then place what it names one hop under it."""
        ip=e.ip
        n=self.press[e.mac]; hard = n>=1 or self.cfg["force"]>=2
        self.store.ask(e.mac,"ASKING",
            f"ask {ip}: who can you see / who are you connected to? "
            f"[press {n+1}{' HARD' if hard else ''}]")
        parts,info,title=self._services(e,hard)
        arp,mac_map=self.snmp_arp(ip)
        for a,m in mac_map.items(): self.ip_macs.setdefault(a,m)
        ads=self.advertise()
        near={a:v for a,v in ads.items() if a in arp}
        lldp=self.snmp_lldp(ip)
        cl=self.client_list(ip) if hard else set()
        if arp: parts.append(f"arp {len(arp)} peer(s)")
        if near: parts.append(f"{len(near)} co-visible advertiser(s)")
        if cl: parts.append(f"{len(cl)} client(s) in admin page")
        if lldp: parts.append("lldp "+",".join(sorted(lldp)[:4]))
        info["arp_table"]=len(arp); info["peers"]=0
        if lldp: info["lldp"]=",".join(sorted(lldp))[:80]
        if self.snmp_walk(ip,CDP_OID): info["cdp"]="yes"
        placed=0
        named=set(arp)|set(near)|cl
        for nip in named:
            if nip in (ip,self.gw,self._local_ip()) or not private_ip(nip): continue
            d=min(self.cfg["max_depth"],e.depth+1)
            mac=self.mac_for(nip) or mac_map.get(nip) or neigh_mac(nip,self.iface) or ip_mac(nip)
            ne,deepened=self.store.place(mac,d,e.mac,ip=nip)
            if deepened and ne:
                placed+=1
                self.emit("log",ne.tier,f"hop {ne.depth} via {e.ip} -> {nip} {ne.name[:16]}")
        if placed:
            self.store.hops+=placed; info["peers"]=placed
            with ThreadPoolExecutor(max_workers=8) as ex:
                list(ex.map(lambda a:self.enrich(*a),
                            [(q,self.mac_for(q) or ip_mac(q)) for q in list(named)[:24]]))
        if parts:
            with self.store.lock: e.replied+=1
            self.press[e.mac]=0
            self.store.ask(e.mac,"REPLY",f"{ip}: "+" | ".join(parts))
            with self.store.lock: e.ble.update({k:v for k,v in info.items() if v})
            if not e.ssid and title: e.ssid=title[:34]
            self.cls.run(e)
        else:
            self.press[e.mac]=n+1
            self.store.ask(e.mac,"NO REPLY",
                           f"{ip}: named nobody, no cache exposed [press {n+1}]")

    def reprobe_router(self):
        self.store.ask(self.gw,"ASKING",f"router {self.gw}: re-enumerate LAN now")
        before=len(self.hosts)
        self.query_router(); self.sweep(None)
        d=len(self.hosts)-before
        if d>0:
            with self.store.lock:
                for x in self.store.ents.values():
                    if x.ip==self.gw: x.replied+=1
            self.store.ask(self.gw,"REPLY",f"router forced to yield {d} new host(s)")
        else:
            self.store.ask(self.gw,"REPLY","router: no change")

    def sweep(self,stop):
        ip,_=subnet_of(self.iface)
        if not ip: return
        base=ip.rsplit(".",1)[0]
        targets=[f"{base}.{n}" for n in range(1,255) if f"{base}.{n}"!=ip]
        hard=self.cfg["force"]>=2
        def ping(t):
            for _ in range(2 if hard else 1):
                subprocess.run(["ping","-c1","-W1","-n","-q",t],stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL,timeout=2)
        with ThreadPoolExecutor(max_workers=48) as ex:
            list(ex.map(ping,targets))
        fresh=[]
        for line in _run(["ip","neigh","show","dev",self.iface]).splitlines():
            m=re.match(r"(\d+\.\d+\.\d+\.\d+).*lladdr ([0-9a-f:]{17})",line)
            if not m: continue
            host,mac=m.group(1),m.group(2)
            if host==ip or host==self.gw: continue
            self.ip_macs[host]=mac
            e,deepened=self.store.place(mac,2,self.gw_mac or self.gw,ip=host)
            if e and deepened:
                fresh.append((host,mac))
                self.emit("log",e.tier,f"wired host {host} {e.name[:18]}")
        if fresh:
            self.store.ask(self.gw,"REPLY",f"router yielded {len(fresh)} wired host(s)")
            with ThreadPoolExecutor(max_workers=12) as ex:
                list(ex.map(lambda a:self.enrich(*a),fresh[:40]))
        self.round+=1
        if fresh or self.round%4==0:
            self.emit("log",UNK,f"eth sweep: {len(self.ip_macs)} hosts ({len(fresh)} new)")

class ManagedScan:
    def __init__(self,iface,store,cfg,cls,emit):
        self.iface,self.store,self.cfg,self.cls,self.emit=iface,store,cfg,cls,emit
        self.last_warn=0
    def run(self,stop):
        self.emit("log",MED,"wifi: managed scan (APs only, no client devices)")
        while not stop.is_set():
            got=False
            if shutil.which("nmcli"):
                out=_run(["nmcli","-t","-f","BSSID,SSID,SIGNAL,FREQ,SECURITY",
                          "dev","wifi","list","--rescan","yes"],25)
                if out: self.parse_nmcli(out); got=True
            if not got:
                out=_run(["iw","dev",self.iface,"scan"],25) or _run(["sudo","-n","iw","dev",self.iface,"scan"],25)
                if out: self.parse_iw(out); got=True
            if not got and now()-self.last_warn>60:
                self.last_warn=now()
                self.emit("log",MED,"wifi: scan denied - use sudo")
            for _ in range(45):
                if stop.is_set(): break
                time.sleep(0.1)
    @staticmethod
    def split_nm(line):
        return [p.replace("\\:",":") for p in re.split(r"(?<!\\):",line)]
    def parse_nmcli(self,out):
        for line in out.splitlines():
            p=self.split_nm(line)
            if len(p)<5: continue
            bssid,ssid,sig,freq,sec=p[0],p[1],p[2],p[3],p[4]
            if not re.match(r"^([0-9A-Fa-f]{2}:){5}[0-9A-Fa-f]{2}$",bssid): continue
            try:
                dbm=int(sig)//2-100; f=int(freq.split()[0])
            except Exception: continue
            e=self.store.upsert(bssid.lower(),dbm,src="wifi",ssid=ssid,ch=freq_ch(f),
                                ble={"open":sec in ("","--")})
            if e: self.cls.run(e); e.consent="managed"
    def parse_iw(self,out):
        cur=None; sig=None; ssid=""; ch=0; op=True
        for line in out.splitlines()+["BSS END"]:
            if line.startswith("BSS "):
                if cur: self.add(cur,sig,ssid,ch,op)
                m=re.search(r"BSS ([0-9a-f:]{17})",line)
                cur=m.group(1) if m else None; sig=None; ssid=""; ch=0; op=True
            elif cur:
                if "signal:" in line:
                    m=re.search(r"signal:\s*(-?\d+)",line)
                    if m: sig=int(m.group(1))
                elif "freq:" in line:
                    m=re.search(r"freq:\s*(\d+)",line)
                    if m: ch=freq_ch(int(m.group(1)))
                elif "SSID:" in line: ssid=line.split("SSID:",1)[1].strip()
                elif "RSN:" in line or "WPA:" in line: op=False
    def add(self,mac,sig,ssid,ch,op):
        if not mac or sig is None: return
        e=self.store.upsert(mac,sig,src="wifi",ssid=ssid,ch=ch,ble={"open":op} if op else {})
        if e: self.cls.run(e); e.consent="managed"

class PyCapture:
    def __init__(self,iface,store,cfg,cls,emit):
        self.iface,self.store,self.cfg,self.cls,self.emit=iface,store,cfg,cls,emit
    @staticmethod
    def _sig(f):
        sizes={0:(8,8),1:(1,1),2:(1,1),3:(4,2),4:(1,1),5:(1,1),6:(1,1),7:(2,2),8:(2,2),
               9:(2,2),10:(2,2),11:(1,1),12:(1,1),13:(8,4),14:(3,1),15:(8,4),16:(12,2),
               17:(12,8),18:(12,2),19:(12,2),20:(12,2),21:(4,4),22:(4,4)}
        off,idx=4,0
        while off+4<=len(f) and idx<96:
            w=struct.unpack_from("<I",f,off)[0]; off+=4
            if w==0: break
            for bit in range(32):
                if not w&(1<<bit): continue
                fi=idx+bit; sz,al=sizes.get(fi,(1,1))
                off=(off+al-1)&~(al-1)
                if off+sz>len(f): return None
                if fi==5: return struct.unpack_from("<b",f,off)[0]
                off+=sz
            idx+=32
        return None
    def run(self,stop):
        try:
            validate_iface(self.iface)
            s=socket.socket(socket.AF_PACKET,socket.SOCK_RAW,0x0003)
            s.bind((self.iface,0)); s.settimeout(1.0)
        except Exception as ex:
            self.emit("log",HIGH,f"wifi capture failed: {ex}"); self.emit("dead","wifi",None); return
        self.emit("log",UNK,f"capture: python af_packet on {self.iface}")
        chans=self.cfg["channels"]; k=0; last=0
        while not stop.is_set():
            if now()-last>self.cfg["dwell"]/1000:
                subprocess.run(["iw","dev",self.iface,"set","channel",str(chans[k%len(chans)])],
                               stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
                k+=1; last=now()
            try: f=s.recv(4096)
            except socket.timeout: continue
            except Exception: break
            if len(f)<40: continue
            rl=f[2]|(f[3]<<8)
            if rl<8 or rl+24>len(f): continue
            sig=self._sig(f)
            if sig is None: continue
            m=f[rl:]; fc=m[0]|(m[1]<<8)
            if (fc>>2)&3: continue
            sub=(fc>>4)&15
            off = 36 if sub in (8,5) else 24 if sub==4 else 28 if sub in (0,2) else None
            if off is None or len(m)<off: continue
            ssid,op,wps="",True,False
            i=off
            while i+2<=len(m):
                iid,ln=m[i],m[i+1]
                if i+2+ln>len(m): break
                if iid==0: ssid=m[i+2:i+2+ln].decode("utf8","replace").strip("\x00")
                elif iid==48: op=False
                elif iid==221 and ln>=4 and m[i+2:i+6]==b"\x00\x50\xf2\x04": wps=True
                i+=2+ln
            mac=":".join(f"{b:02x}" for b in m[10:16])
            e=self.store.upsert(mac,sig,src="wifi",ssid=ssid,ch=chans[k%len(chans)],
                                ble={"open":op,"wps":wps} if (op or wps) else {})
            if e: self.cls.run(e)
        try: s.close()
        except Exception: pass

class RustPump:
    def __init__(self,binp,iface,cfg,store,cls,emit):
        self.binp,self.iface,self.cfg,self.store,self.cls,self.emit=binp,iface,cfg,store,cls,emit
    def run(self,stop):
        try:
            p=subprocess.Popen([self.binp,"--iface",self.iface,
                "--channels",",".join(map(str,self.cfg["channels"])),
                "--dwell",str(self.cfg["dwell"])],
                stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,bufsize=1)
        except Exception as ex:
            self.emit("log",HIGH,f"sidecar failed: {ex}"); self.emit("dead","wifi",None); return
        self.emit("log",UNK,"capture: rust sidecar")
        for line in p.stdout:
            if stop.is_set(): break
            try: d=json.loads(line)
            except Exception: continue
            e=self.store.upsert(d["mac"],d["rssi"],src="wifi",ssid=d.get("ssid",""),ch=d.get("ch"),
                                ble={"open":d.get("open"),"wps":d.get("wps")} if (d.get("open") or d.get("wps")) else {})
            if e: self.cls.run(e)
        try: p.terminate()
        except Exception: pass

class BtProbe:
    """Bluetooth interrogator.  Mirrors EthProbe end to end, and presses hard.

    The adapter is the router: it is pressed first, for its own address, address type,
    name, class, modalias and profile list.  Peers are the sweep: everything BlueZ
    knows is enumerated and then worked over, in its own session, with an escalating
    ladder that grows each time it stays quiet —

      passive self-report -> l2ping baseband pressure -> remote name demand ->
      SDP browse + per-protocol service search -> connect and full GATT enumeration
      -> RFCOMM and L2CAP channel opens -> PAN connect for its handed-out address ->
      pairing attempt to unlock protected names.

    Discovery runs on the BlueZ ladder (btmon -> dbus-monitor -> bluetoothctl) so RSSI
    keeps flowing while interrogation happens on a second thread.  Control is done over
    busctl because bluetoothctl's non-interactive output is unreliable on BlueZ >= 5.55
    and `bluetoothctl list` no longer prints the hciN node at all.
    """
    def __init__(self,dev,path,store,cfg,cls,emit):
        self.dev,self.adapter,self.store,self.cfg,self.cls,self.emit=dev,path or "/org/bluez/"+dev,store,cfg,cls,emit
        self.lock=threading.RLock()
        self.hits=defaultdict(list); self.seen={}; self.devices=set()
        self.adv=0; self.proc=None; self.filtered=False; self.warned=False
        self.round=0; self.adapter_mac=""; self.adapter_done=False
        self.interrogated={}; self.press=defaultdict(int); self.last_inq=0.0
    # ---- dbus plumbing
    def _call(self,*a):
        # the -- stops getopt from eating negative values such as RSSI -100
        return _proc(["busctl","--system","--","call",*a],10)
    def _get(self,prop):
        return _proc(["busctl","--system","get-property","org.bluez",self.adapter,
                      "org.bluez.Adapter1",prop],6)
    def _set(self,prop,sig,val):
        return _proc(["busctl","--system","set-property","org.bluez",self.adapter,
                      "org.bluez.Adapter1",prop,sig,val],6)
    def props(self,path,iface):
        """Read every property of one D-Bus interface in a single shot."""
        out=_run(["busctl","--system","introspect","org.bluez",path,iface],8)
        d={}
        for line in out.splitlines():
            m=re.match(r"\.(\w+)\s+property\s+(\S+)\s*(.*)$",line)
            if not m: continue
            key,sig,val=m.group(1),m.group(2),m.group(3).strip()
            if sig.startswith("a"):
                d[key]=re.findall(r'"([^"]*)"',val)
            elif sig=="s":
                q=re.search(r'"([^"]*)"',val); d[key]=q.group(1) if q else ""
            elif sig=="b":
                d[key]=val.split()[0]=="true" if val else False
            elif sig in ("y","n","q","i","u","x","t"):
                d[key]=val.split()[0] if val else ""
        return d
    def devpath(self,mac):
        p=f"/org/bluez/{self.dev}/dev_"+mac.replace(":","_").upper()
        return p if "org.bluez.Device1" in _run(["busctl","--system","introspect","org.bluez",p],5) else ""
    def read_char(self,path):
        """Read a GATT characteristic and decode its value as text."""
        rc,out,err=self._call("org.bluez",path,"org.bluez.GattCharacteristic1","ReadValue","a{sv}","0")
        if rc!=0: return ""
        body=out.split("=",1)[-1] if "=" in out else out
        vals=[int(x,16) for x in re.findall(r"\b[0-9a-f]{2}\b",body)]
        if not vals: return ""
        try: txt=bytes(vals).decode("utf8","replace")
        except Exception: return ""
        return txt.strip("\x00 \r\n\t")
    # ---- raw-link pressure
    def _l2ping(self,mac,count=3):
        """L2CAP echo: makes the baseband answer whether or not it is connected."""
        if not shutil.which("l2ping"): return None
        rc,out,err=_proc(["l2ping","-i",self.dev,"-c",str(count),"-s","44","-t","3",mac],4+count*4)
        rtts=[int(m.group(1)) for m in re.finditer(r"time (\d+) ms",out)]
        return sum(rtts)/len(rtts) if rtts else None
    def _name(self,mac,tries=3):
        """Remote name request, repeated, with a BlueZ cache fallback."""
        for i in range(max(1,tries)):
            if shutil.which("hcitool"):
                n=_run(["hcitool","-i",self.dev,"name",mac],8).strip()
                if n and not n.lower().startswith(("name request","not found",
                                                   "device is not","can't")):
                    return n
            if shutil.which("bluetoothctl"):
                out=_run(["bluetoothctl","info",mac],8)
                m=re.search(r"(?m)^\s*(?:Name|Alias):\s*(.+)$",out)
                if m: return m.group(1).strip()[:34]
            time.sleep(0.25+i*0.35)
        return ""
    def _link(self,mac):
        """Link quality / rssi / tx power on an established link."""
        if not shutil.which("hcitool"): return {}
        out={}
        for key,cmd in (("rssi",["hcitool","-i",self.dev,"rssi",mac]),
                        ("lq",["hcitool","-i",self.dev,"lq",mac]),
                        ("txp",["hcitool","-i",self.dev,"tpl",mac])):
            v=_run(cmd,5).strip()
            m=re.search(r"(-?\d+)",v)
            if m: out[key]=m.group(1)
        return out
    def _rfcomm(self,mac,ch,t=2.0):
        try:
            s=socket.socket(socket.AF_BLUETOOTH,socket.SOCK_STREAM,socket.BTPROTO_RFCOMM)
            s.settimeout(t); s.connect((mac,int(ch))); s.close(); return True
        except Exception: return False
    def _l2cap(self,mac,psm,t=1.5):
        try:
            s=socket.socket(socket.AF_BLUETOOTH,socket.SOCK_SEQPACKET,socket.BTPROTO_L2CAP)
            s.settimeout(t); s.connect((mac,int(psm))); s.close(); return True
        except Exception: return False
    # ---- lifecycle
    def _resolve(self):
        if self.adapter and "StartDiscovery" in _run(
                ["busctl","--system","introspect","org.bluez",self.adapter,"org.bluez.Adapter1"],5):
            return True
        for m in re.finditer(r"/org/bluez/(hci\d+)",_run(["busctl","--system","tree","org.bluez"],6)):
            self.dev=m.group(1); self.adapter=m.group(0)
            self.emit("log",UNK,f"bt: resolved adapter path {self.adapter}"); return True
        for d in detect_bt(deep=True):
            self.dev=d["dev"]; self.adapter=d["path"]
            self.emit("log",UNK,f"bt: recovered {self.dev} via {d['src']}"); return True
        return False
    def _power_on(self):
        rc,out,err=self._get("Powered")
        if out.strip().endswith("true"): return True
        _run(["rfkill","unblock","bluetooth"],4)
        rc,out,err=self._set("Powered","b","true")
        if rc!=0: self.emit("log",MED,f"bt: power on refused ({(err or out).strip()[:60]})")
        for _ in range(8):
            time.sleep(0.25)
            rc,out,err=self._get("Powered")
            if out.strip().endswith("true"): return True
        return False
    def _start(self):
        # a filter set while discovery is running is rejected -> always stop first
        self._call("org.bluez",self.adapter,"org.bluez.Adapter1","StopDiscovery")
        # 3 entries first; if the parser still objects, fall back to the one entry
        # that actually matters (DuplicateData drives the RSSI update rate)
        filters=(("a{sv}","3","DuplicateData","b","true","Transport","s","auto","RSSI","n","-100"),
                 ("a{sv}","1","DuplicateData","b","true"))
        self.filtered=False
        for sig in filters:
            rc,out,err=self._call("org.bluez",self.adapter,"org.bluez.Adapter1",
                                  "SetDiscoveryFilter",*sig)
            if rc==0:
                self.filtered=True
                break
            if not self.warned:
                self.warned=True
                self.emit("log",MED,f"bt: discovery filter rejected ({(err or out).strip()[:60]})")
        # Transport is omitted on the fallback: default 'auto' covers BR/EDR and LE
        rc2,out2,err2=self._call("org.bluez",self.adapter,"org.bluez.Adapter1","StartDiscovery")
        return rc2,(err2 or out2 or "").strip()
    def _stop(self):
        self._call("org.bluez",self.adapter,"org.bluez.Adapter1","StopDiscovery")
    def _sources(self):
        """Best source first.  btmgmt and bluetoothctl print address + rssi + name
        in one line and do not depend on bluetoothd; btmon needs root and its
        output has to be read event-block by event-block."""
        lb=lambda c:(["stdbuf","-oL"]+c) if shutil.which("stdbuf") else c
        out=[]
        if os.geteuid()==0 and shutil.which("btmgmt"):
            out.append(("btmgmt",lb(["btmgmt","find","-l"])))
        if os.geteuid()==0 and shutil.which("btmon"):
            out.append(("btmon",lb(["btmon","-i",str(dev_index(self.dev))])))
        if shutil.which("dbus-monitor"):
            out.append(("dbus-monitor",lb(["dbus-monitor","--system",
                "type='signal',sender='org.bluez',"
                "interface='org.freedesktop.DBus.ObjectManager',member='InterfacesAdded'",
                "type='signal',sender='org.bluez',"
                "interface='org.freedesktop.DBus.Properties',member='PropertiesChanged'"])))
        return out
    def _open_source(self):
        for label,cmd in self._sources():
            if not cmd: continue
            try:
                self.proc=subprocess.Popen(cmd,stdout=subprocess.PIPE,
                                           stderr=subprocess.DEVNULL,text=True,bufsize=1)
            except Exception as ex:
                self.emit("log",MED,f"bt: {label} failed to start ({ex})")
                self.proc=None; continue
            time.sleep(0.4)
            if self.proc.poll() is None: return label
            self._kill()
        return ""
    def _kill(self):
        p=self.proc
        if not p: return
        try: p.terminate()
        except Exception: pass
        try: p.wait(timeout=2)
        except Exception:
            try: p.kill()
            except Exception: pass
        self.proc=None
    def run(self,stop):
        try: validate_bt(self.dev)
        except CapError as ex:
            self.emit("log",HIGH,f"bt: {ex}"); self.emit("dead","bt",None); return
        self.emit("log",UNK,f"bt: opening {self.dev}")
        if not self._resolve():
            self.emit("log",MED,"bt: no adapter path resolvable")
            return self._fallback(stop)
        _run(["rfkill","unblock","bluetooth"],4)
        if not self._power_on():
            self.emit("log",MED,"bt: adapter will not power on (rfkill / firmware / bluetoothd)")
            return self._fallback(stop)
        rc,msg=self._start()
        if rc!=0 and "in progress" not in msg.lower():
            self.emit("log",MED,f"bt: discovery refused ({msg[:70] or 'rc %d'%rc})")
            return self._fallback(stop)
        self.emit("log",UNK,"bt: discovery active"+("" if self.filtered else " (default filter)"))
        src=self._open_source()
        if not src:
            self.emit("log",MED,"bt: no usable monitor - bluetoothctl fallback")
            self._stop(); return self._fallback(stop)
        self.emit("log",UNK,f"bt: source {src}")
        threading.Thread(target=self._keep,args=(stop,),daemon=True).start()
        threading.Thread(target=self._loop,args=(stop,),daemon=True).start()
        try:
            self._pump(src,stop)
        except Exception as ex:
            self.emit("log",MED,f"bt: monitor ended ({ex})")
        finally:
            self._kill(); self._stop()
        if not stop.is_set(): self._fallback(stop)
    def _keep(self,stop):
        while not stop.is_set():
            for _ in range(600):
                if stop.is_set(): return
                time.sleep(0.1)
            self._stop(); time.sleep(0.4); self._start()
    def _loop(self,stop):
        """Interrogation rounds, paced like the eth re-probe interval."""
        for _ in range(20):
            if stop.is_set(): return
            time.sleep(0.1)
        while not stop.is_set():
            try:
                self.query_adapter()
                if now()-self.last_inq>20: self.inquiry()
                self.sweep()
            except Exception:
                logerr("bt loop"); self.emit("log",MED,"bt: round error (errors.log)")
            for _ in range(int(max(15,self.cfg["bt_interval"])*10)):
                if stop.is_set(): break
                time.sleep(0.1)
    def _hb(self,last):
        t=time.time()
        if t-last>15:
            self.emit("log",UNK,f"bt: {self.adv} adv, {len(self.devices)} devices")
            if self.adv==0:
                self.emit("log",MED,"bt: no adverts - another scanner may hold hci")
            return t
        return last
    # ---- parsers
    def _pump(self,src,stop):
        return {"btmon":self._pump_btmon,"btmgmt":self._pump_btmgmt,
                "bluetoothctl":self._pump_ctl}.get(src,self._pump_dbus)(stop)

    def _pump_btmgmt(self,stop):
        cur=""; last_hb=time.time()
        for line in self.proc.stdout:
            if stop.is_set(): break
            m=re.search(r"dev_found:\s*([0-9A-Fa-f:]{17})",line)
            if m: cur=m.group(1).lower()
            if cur:
                m=re.search(r"\brssi\s+(-?\d+)",line)
                if m: self._rec(cur,int(m.group(1)))
                m=re.search(r"^\s+name\s+(.+?)\s*$",line)
                if m: self._meta(cur,ssid=m.group(1)[:34])
            last_hb=self._hb(last_hb)

    def _pump_ctl(self,stop):
        cur=""; last_hb=time.time()
        for line in self.proc.stdout:
            if stop.is_set(): break
            m=re.search(r"Device ([0-9A-Fa-f:]{17})(?:\s+(.*))?$",line)
            if m:
                cur=m.group(1).lower(); rest=(m.group(2) or "").strip()
                r=re.search(r"RSSI:\s*(-?\d+)",rest)
                if r: self._rec(cur,int(r.group(1)))
                nm=re.search(r"(?:Name|Alias):\s*(.+)$",rest)
                if nm: self._meta(cur,ssid=nm.group(1).strip()[:34])
                elif rest and ":" not in rest and rest.upper()!=cur.upper():
                    self._meta(cur,ssid=rest[:34])
            elif cur:
                r=re.search(r"RSSI:\s*(-?\d+)",line)
                if r: self._rec(cur,int(r.group(1)))
            last_hb=self._hb(last_hb)
    def _pump_btmon(self,stop):
        # btmon interleaves controller and peer blocks; an Address only means
        # something inside its own block, so reset at every packet header.
        cur=""; last_hb=time.time()
        for line in self.proc.stdout:
            if stop.is_set(): break
            if re.match(r"^[<>]\s",line): cur=""
            m=re.search(r"Address:\s*([0-9A-Fa-f:]{17})",line)
            if m:
                cur=m.group(1).lower()
                m2=re.search(r"RSSI:\s*(-?\d+)",line)
                if m2: self._rec(cur,int(m2.group(1)))
            elif cur:
                m=re.search(r"\bRSSI:\s*(-?\d+)",line)
                if m: self._rec(cur,int(m.group(1)))
                m=re.search(r"\bClass:\s*0x([0-9A-Fa-f]{6})",line)
                if m: self._meta(cur,ble={"classic":True,"cls":m.group(1).lower()})
                m=re.search(r"\bName:\s*(\S.*?)\s*$",line)
                if m: self._meta(cur,ssid=m.group(1))
            last_hb=self._hb(last_hb)
    def _pump_dbus(self,stop):
        cur=""; prop=""; last_hb=time.time()
        for line in self.proc.stdout:
            if stop.is_set(): break
            m=re.search(r"dev_([0-9A-Fa-f]{2}(?:_[0-9A-Fa-f]{2}){5})",line)
            if m: cur=m.group(1).replace("_",":").lower(); prop=""
            if line.lstrip().startswith("variant"):
                if prop=="Address":
                    m=re.search(r"\b([0-9A-Fa-f]{2}(?::[0-9A-Fa-f]{2}){5})\b",line)
                    if m: cur=m.group(1).lower()
                elif prop=="RSSI" and cur:
                    m=re.search(r"\bint16\s+(-?\d+)",line)
                    if m: self._rec(cur,int(m.group(1)))
                elif prop in ("Name","Alias") and cur:
                    m=re.search(r'STRING "([^"]{1,34})"',line,re.I)
                    if m: self._meta(cur,ssid=m.group(1))
                elif prop=="Class" and cur:
                    m=re.search(r"\buint32\s+(\d+)",line)
                    if m: self._meta(cur,ble={"classic":True,"cls":"%06x"%int(m.group(1))})
                prop=""
            else:
                m=re.search(r'string "([A-Za-z][A-Za-z0-9]*)"',line)
                if m: prop=m.group(1)
            last_hb=self._hb(last_hb)
    # ---- sinks
    def _rec(self,addr,rssi,ble=None,ssid="",src="bt"):
        if not addr: return
        t=time.time()
        with self.lock:
            if t-self.seen.get(addr,0)<0.4: return
            self.seen[addr]=t
            self.hits[addr].append((t,rssi))
            if len(self.hits[addr])>40: self.hits[addr]=self.hits[addr][-40:]
            self.adv+=1; self.devices.add(addr)
        e=self.store.upsert(addr,rssi,src=src,ssid=ssid,depth=2,parent=self.adapter_mac,ble=ble or {})
        if e: self.cls.run(e)
    def _meta(self,addr,ble=None,ssid=""):
        """Class / name metadata: attach without disturbing the RSSI average."""
        if not addr: return
        e=self.store.ents.get(addr)
        if e is None:
            e=self.store.upsert(addr,-70,src="bt",ssid=ssid,depth=2,parent=self.adapter_mac,ble=ble or {})
        else:
            if ble:
                with self.store.lock: e.ble.update(ble)
            if ssid and not e.ssid: e.ssid=ssid[:34]
        if e: self.cls.run(e)
    def ask(self,mac):
        t=time.time()
        with self.lock:
            hist=[r for (ts,r) in self.hits.get(mac,[]) if t-ts<8]
        if not hist: return ("absent",-90.0,0)
        return ("present",sum(hist)/len(hist),len(hist))
    # ---- active inquiry
    def inquiry(self,seconds=8):
        """Active scan: makes the neighbourhood answer instead of waiting for
        adverts.  btmgmt gives address + rssi + name, bluetoothctl gives
        address + rssi, hcitool gives address + name.  Whichever exists is used."""
        if now()-self.last_inq < 20: return 0
        self.last_inq=now()
        tmo=shutil.which("timeout")
        n=0
        if os.geteuid()==0 and tmo and shutil.which("btmgmt"):
            rc,out,err=_proc([tmo,str(seconds),"btmgmt","find","-l"],seconds+6)
            cur=""
            for line in out.splitlines():
                m=re.search(r"dev_found:\s*([0-9A-Fa-f:]{17})",line)
                if m: cur=m.group(1).lower()
                if not cur: continue
                r=re.search(r"\brssi\s+(-?\d+)",line)
                if r: self._rec(cur,int(r.group(1))); n+=1
                nm=re.search(r"^\s+name\s+(.+?)\s*$",line)
                if nm: self._meta(cur,ssid=nm.group(1)[:34])
        if n==0 and shutil.which("bluetoothctl"):
            rc,out,err=_proc(["bluetoothctl","--timeout",str(seconds),"scan","on"],seconds+8)
            cur=""
            for line in out.splitlines():
                m=re.search(r"Device ([0-9A-Fa-f:]{17})(?:\s+(.*))?$",line)
                if not m: continue
                cur=m.group(1).lower(); rest=(m.group(2) or "")
                r=re.search(r"RSSI:\s*(-?\d+)",rest)
                if r: self._rec(cur,int(r.group(1))); n+=1
                nm=re.search(r"(?:Name|Alias):\s*(.+)$",rest)
                if nm: self._meta(cur,ssid=nm.group(1).strip()[:34])
        if n==0 and tmo and shutil.which("hcitool"):
            rc,out,err=_proc([tmo,str(seconds),"hcitool","-i",self.dev,
                              "lescan","--duplicates"],seconds+6)
            for line in out.splitlines():
                m=re.match(r"([0-9A-Fa-f:]{17})\s+(.*)",line.strip())
                if m: self._meta(m.group(1).lower(),ssid=m.group(2).strip()[:34]); n+=1
        if n: self.emit("log",UNK,f"bt inquiry: {n} device(s) forced to answer")
        return n
    # ---- interrogation (the press)
    def query_adapter(self):
        """Adapter self-report: address, address type, name, class, modalias, profiles."""
        if self.adapter_done and self.adapter_mac: return
        p=self.props(self.adapter,"org.bluez.Adapter1")
        if not p:
            self.store.ask(self.adapter,"NO REPLY","adapter: no Adapter1 properties"); return
        mac=(p.get("Address") or "").lower()
        name=p.get("Alias") or p.get("Name") or ""
        if mac: self.adapter_mac=mac
        ident=mac or self.adapter
        self.store.ask(ident,"ASKING",f"press adapter {self.dev}: address / name / class?")
        bits=[]
        if mac: bits.append(f"address {mac}")
        if p.get("AddressType"): bits.append("addrtype "+p["AddressType"])
        if name: bits.append(f'name "{name[:32]}"')
        if p.get("Class"): bits.append("class "+p["Class"])
        if p.get("Modalias"): bits.append("modalias "+p["Modalias"][:40])
        if p.get("UUIDs"): bits.append(f"{len(p['UUIDs'])} profile uuid(s)")
        if p.get("Discoverable"): bits.append("discoverable")
        if p.get("Powered") is False: bits.append("powered off")
        e=self.store.upsert(ident,-30,src="bt",depth=1,parent="",model=name[:40],
                            ble={"adapter":True,"cls":p.get("Class",""),
                                 "uuids":p.get("UUIDs") or []})
        if e:
            if name and not e.ssid: e.ssid=name[:34]
            self.cls.run(e)
        self.store.ask(ident,"REPLY",f"adapter {self.dev}: "+(" | ".join(bits) or "no detail"))
        self.emit("log",UNK,f"bt adapter {self.dev}: "+(" ".join(bits[:3]) or "anonymous"))
        self.adapter_done=True
    def sdp(self,mac,hard=False):
        """SDP browse: the bluetooth port scan.  Hard mode adds per-protocol searches."""
        keep=[]; seen=set()
        if not shutil.which("sdptool"):
            return self._uuids(mac)
        cmds=[["sdptool","browse",mac]]
        if hard:
            cmds=[["sdptool","browse","--tree","--profiles",mac],
                  ["sdptool","records",mac],
                  ["sdptool","search","--bdaddr",mac,"0x0100"],
                  ["sdptool","search","--bdaddr",mac,"0x0003"]]
        keep=[]; seen=set()
        for cmd in cmds:
            rc,out,err=_proc(cmd,14)
            if not out: continue
            for line in out.splitlines():
                s=line.strip(); hit=""
                if s.startswith("Service Name:"): hit=s
                elif s.startswith("Service RecHandle:"): hit="rec "+s.split(":")[-1].strip()
                elif s.startswith(("Channel:","PSM:")): hit=s
                elif re.match(r"^0x[0-9a-fA-F]{4,8}$",s): hit=s
                if hit and hit not in seen:
                    seen.add(hit); keep.append(hit)
            if len(keep)>=24: break
        return keep[:40] or self._uuids(mac)

    def _uuids(self,mac):
        """Profile UUIDs out of the BlueZ cache: sdptool's replacement."""
        if not shutil.which("bluetoothctl"): return []
        out=_run(["bluetoothctl","info",mac],8)
        return [m.group(1) for m in re.finditer(r"(?m)^\s*UUID:\s*(\S+)",out)][:40]
    def gatt(self,mac,hard=False):
        """Connect, enumerate services, read name/appearance/maker (+all in hard mode)."""
        path=self.devpath(mac)
        if not path: return {}
        rc,out,err=self._call("org.bluez",path,"org.bluez.Device1","Connect")
        if rc!=0 and "already" not in (out+err).lower(): return {}
        vals={}; budget=time.time()+(16 if hard else 8)
        try:
            time.sleep(1.3)
            tree=_run(["busctl","--system","tree","org.bluez"],10)
            svcs=sorted(set(re.findall(re.escape(path)+r"/service\d+",tree)))
            if svcs: vals["gatt_services"]=len(svcs)
            chars=[]
            for svc in svcs:
                su=(self.props(svc,"org.bluez.GattService1").get("UUID") or "").lower()
                if su: vals.setdefault("gatt_uuids",[]).append(su)
                chars+=sorted(set(re.findall(re.escape(svc)+r"/char\d+",tree)))
            if hard:
                for c in chars[:60]:
                    if time.time()>budget: break
                    ch=self.props(c,"org.bluez.GattCharacteristic1")
                    uuid=(ch.get("UUID") or "").lower()
                    if "read" not in [str(x).lower() for x in (ch.get("Flags") or [])]: continue
                    v=self.read_char(c)
                    if not v: continue
                    key=GATT_KEYS.get(uuid)
                    if key: vals[key]=v[:40]
                    else: vals.setdefault("gatt_values",[]).append(f"{uuid[:8]}={v[:20]}")
                    if len(vals.get("gatt_values",[]))>=12: break
            else:
                for c in chars:
                    uuid=(self.props(c,"org.bluez.GattCharacteristic1").get("UUID") or "").lower()
                    key=GATT_KEYS.get(uuid)
                    if not key: continue
                    v=self.read_char(c)
                    if v: vals[key]=v[:40]
        finally:
            self._call("org.bluez",path,"org.bluez.Device1","Disconnect")
        return vals
    def net_of(self,e):
        iface=e.ble.get("net_iface","")
        if not iface: return ""
        m=re.search(r"inet (\d+\.\d+\.\d+\.\d+)",_run(["ip","-4","addr","show","dev",iface]))
        return m.group(1) if m else ""
    def pan(self,e,mac):
        """Bring up the PAN link and take the address it hands out."""
        path=self.devpath(mac)
        if not path: return ""
        net=self.props(path,"org.bluez.Network1")
        if not net: return ""
        uuid=net.get("UUID") or "00001116-0000-1000-8000-00805f9b34fb"
        rc,out,err=self._call("org.bluez",path,"org.bluez.Network1","Connect",uuid)
        if rc!=0 and "already" not in (out+err).lower(): return ""
        for _ in range(10):
            time.sleep(0.4)
            ip=self.net_of(e)
            if ip: return ip
        return ""
    def pair(self,mac):
        """SSP attempt, to unlock names and protected GATT."""
        if not shutil.which("bluetoothctl"): return ""
        rc,out,err=_proc(["bluetoothctl","--timeout","12","--","pair",mac],18)
        txt=(out+err).lower()
        if "successful" in txt or "already" in txt: return "ok"
        return ""
    def interrogate(self,e,quiet=False,hard=None):
        """Work one device over.  Returns the findings; raises its press count if silent."""
        mac=e.mac; who=f"{e.name[:20]} ({mac})"
        n=self.press[mac]
        if hard is None: hard = n>=1 or self.cfg["force"]>=2
        if not quiet:
            self.store.ask(mac,"ASKING",
                f"press {who}: name / address / class / services [press {n+1}{' HARD' if hard else ''}]")
        found=[]; info={}
        # 1 — passive self-report
        path=self.devpath(mac)
        if path:
            p=self.props(path,"org.bluez.Device1")
            for k in ("Name","Alias","Icon","AddressType","Class","Appearance","TxPower","Modalias"):
                if p.get(k) not in (None,""): info[k]=p[k]
            if p.get("UUIDs"): info["uuids"]=p["uuids"]
            for k in ("ManufacturerData","ServiceData"):
                if p.get(k): info[k]=p[k]
            net=self.props(path,"org.bluez.Network1")
            if net.get("Interface"):
                info["net_iface"]=net["Interface"]; info["net_uuid"]=net.get("UUID","")
            if p.get("Name"): found.append(f'name "{p["Name"][:32]}"')
            if p.get("Alias") and p.get("Alias")!=p.get("Name"): found.append(f'alias "{p["Alias"][:32]}"')
            if p.get("AddressType"): found.append("addrtype "+p["AddressType"])
            if p.get("Class"): found.append("class "+p["Class"])
            if p.get("Icon"): found.append("icon "+p["Icon"])
            if p.get("TxPower"): found.append("txpower "+p["TxPower"])
            if p.get("Modalias"): found.append("modalias "+p["Modalias"][:32])
            if p.get("ManufacturerData"): found.append("manuf blob")
            if info.get("net_iface"): found.append("PAN "+info["net_iface"])
            # 2 — baseband pressure
            rtt=self._l2ping(mac,1 if not hard else 4)
            if rtt is not None:
                info["rtt_ms"]=f"{rtt:.0f}"; found.append(f"l2ping {rtt:.0f} ms")
            link=self._link(mac)
            if link:
                info["link"]=link
                found.append("link "+"/".join(f"{k}={v}" for k,v in link.items()))
        # 3 — demand the name
        if not info.get("Name"):
            nm=self._name(mac,2 if not hard else 4)
            if nm: info["l2cap_name"]=nm; found.append(f'name forced "{nm[:32]}"')
        # 4 — services
        sdp=self.sdp(mac,hard=hard)
        if sdp:
            info["sdp"]=sdp; found.append(f"sdp {len(sdp)} record(s)")
        # 5 — connect and enumerate
        gatt=self.gatt(mac,hard=hard)
        if gatt:
            info.update(gatt)
            if gatt.get("gatt_name"): found.append(f'gatt name "{gatt["gatt_name"][:32]}"')
            if gatt.get("gatt_appearance"): found.append("gatt appearance")
            if gatt.get("gatt_maker"): found.append(f'maker "{gatt["gatt_maker"][:32]}"')
            if gatt.get("gatt_services"): found.append(f"{gatt['gatt_services']} gatt service(s)")
            if gatt.get("gatt_values"): found.append(f"{len(gatt['gatt_values'])} readable value(s)")
        # 6 — open the channels SDP just advertised
        if hard:
            chans=[int(m.group(1)) for m in re.finditer(r"Channel:\s*(\d+)"," ".join(sdp))]
            psms=[int(m.group(1)) for m in re.finditer(r"PSM:\s*(\d+)"," ".join(sdp))]
            if chans:
                ok=[c for c in chans[:6] if self._rfcomm(mac,c)]
                if ok: info["rfcomm"]=ok; found.append("rfcomm open "+",".join(map(str,ok)))
            if psms:
                ok=[p for p in psms[:6] if self._l2cap(mac,p)]
                if ok: info["l2cap"]=ok; found.append("l2cap open "+",".join(map(str,ok)))
        # 7 — pull a network address out of PAN
        if info.get("net_iface"):
            ip=self.pan(e,mac)
            if ip: e.ip=ip; found.append("ip "+ip)
        # 8 — pair to unlock protected names
        if hard and not (info.get("Name") or info.get("l2cap_name") or info.get("gatt_name")):
            st=self.pair(mac)
            if st:
                info["paired"]=True; found.append("pair "+st)
                nm=self._name(mac,1)
                if nm: info["l2cap_name"]=nm; found.append(f'name "{nm[:32]}"')
        if info:
            with self.store.lock: e.ble.update(info)
            nm=info.get("gatt_name") or info.get("l2cap_name") or info.get("Name") or info.get("Alias")
            if nm and not e.ssid: e.ssid=nm[:34]
            if info.get("Class"):
                try:
                    cod=int(info["Class"],16); maj=(cod>>8)&0x1f; mn=(maj,(cod>>2)&0x3f)
                    if BT_MAJOR.get(maj): e.model=BT_MAJOR[maj]
                    if BT_MINOR.get(mn): e.model=BT_MINOR[mn]
                except Exception: pass
            self.cls.run(e)
        if found:
            self.press[mac]=0
            if not quiet: self.store.ask(mac,"REPLY",f"{who}: "+" | ".join(found))
        else:
            self.press[mac]=n+1
            if not quiet:
                self.store.ask(mac,"NO REPLY",
                               f"{who}: silent to {n+1} press(es), escalating next pass")
        return found
    def ask_device(self,e):
        """Walker entry point: presence check plus a full press."""
        who=f"{e.name[:20]} ({e.mac})"
        st,rssi,_=self.ask(e.mac)
        if st=="absent" and now()-e.last<20: st="present"
        self.store.ask(e.mac,"ASKING",f"press {who}: present? name / class / services?")
        found=self.interrogate(e,quiet=True)
        if st=="present" or found:
            with self.store.lock: e.replied+=1
            parts=[f"audible {rssi:.0f} dBm"] if st=="present" else []
            parts.extend(found)
            self.store.ask(e.mac,"REPLY",f"{who}: "+(" | ".join(parts) or "present"))
        else:
            self.store.ask(e.mac,"NO REPLY",f"{who}: gone from range, will press harder")
    def reprobe_adapter(self):
        self.store.ask(self.adapter_mac or self.adapter,"ASKING",
                       f"adapter {self.dev}: re-enumerate peers now")
        before=len(self.devices)
        self.adapter_done=False; self.query_adapter(); self.inquiry(); self.sweep(force=True)
        d=len(self.devices)-before
        if d>0:
            with self.store.lock:
                for x in self.store.ents.values():
                    if x.ble.get("adapter"): x.replied+=1
            self.store.ask(self.adapter_mac or self.adapter,"REPLY",
                           f"adapter forced to yield {d} new peer(s)")
        else:
            self.store.ask(self.adapter_mac or self.adapter,"REPLY","adapter: no change")
    def sweep(self,force=False):
        """Enumerate every peer BlueZ knows and press the ones that are due."""
        peers=[]
        for m in re.finditer(r"/org/bluez/hci\d+/dev_([0-9A-Fa-f]{2}(?:_[0-9A-Fa-f]{2}){5})",
                             _run(["busctl","--system","tree","org.bluez"],10)):
            mac=m.group(1).replace("_",":").lower()
            if mac not in peers: peers.append(mac)
        for mac in list(self.devices):
            if mac not in peers: peers.append(mac)
        if len(peers)<6: self.inquiry()
        cd=max(15,self.cfg["bt_interval"]); fresh=0
        def due(mac):
            if force: return True
            base=cd
            e=self.store.ents.get(mac)
            if e and e.replied==0: base=max(5,cd//3)   # unanswered get pressed sooner
            return now()-self.interrogated.get(mac,0) >= base
        order=sorted(peers,key=lambda m:(self.store.ents[m].replied if m in self.store.ents else 0,
                                         self.interrogated.get(m,0)))
        for mac in order:
            if not due(mac): continue
            self.interrogated[mac]=now()
            e=self.store.ents.get(mac)
            if e is None:
                e=self.store.upsert(mac,-70,src="bt",depth=2,parent=self.adapter_mac)
                if e: self.cls.run(e)
            if e is None: continue
            try: self.interrogate(e)
            except Exception:
                logerr("bt interrogate"); self.store.ask(mac,"NO REPLY",f"{mac}: press error")
            fresh+=1
            if fresh>=8: break
        self.round+=1
        if fresh or self.round%4==0:
            self.emit("log",UNK,f"bt sweep: {len(peers)} known, {fresh} pressed")
    # ---- last resort
    def _fallback(self,stop):
        if shutil.which("btmgmt") or shutil.which("bluetoothctl"):
            self.emit("log",UNK,"bt: polling fallback (no monitor channel)")
            misses=0
            while not stop.is_set():
                if self.inquiry(10)==0:
                    misses+=1
                    if misses%3==0:
                        self.emit("log",MED,"bt: fallback quiet - check rfkill and that "
                                            "peers are in pairing/connectable mode")
                else: misses=0
                for _ in range(150):
                    if stop.is_set(): return
                    time.sleep(0.1)
            return
        if False:
            while not stop.is_set():
                try:
                    p=subprocess.Popen(["bluetoothctl"],stdin=subprocess.PIPE,
                        stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,bufsize=1)
                except Exception as ex:
                    self.emit("log",MED,f"bluetoothctl failed: {ex}"); break
                try:
                    p.stdin.write("scan on\n"); p.stdin.flush()
                except Exception: pass
                last_hb=time.time()
                for line in p.stdout:
                    if stop.is_set(): break
                    m=re.search(r"Device ([0-9A-F:]{17})\s*(.*)",line)
                    if not m: last_hb=self._hb(last_hb); continue
                    addr=m.group(1).lower(); rest=m.group(2)
                    r=re.search(r"RSSI:\s*0x[0-9a-fA-F]+\s*\((-?\d+)\)",rest)
                    if r: self._rec(addr,int(r.group(1)))
                    else:
                        nm=re.search(r"(?:Name|Alias):\s*(.+)$",rest)
                        if nm: self._meta(addr,ssid=nm.group(1).strip())
                        elif rest and ":" not in rest: self._meta(addr,ssid=rest.strip())
                    last_hb=self._hb(last_hb)
                try:
                    p.stdin.write("quit\n"); p.stdin.flush(); p.terminate()
                except Exception: pass
            return
        if shutil.which("hcitool"):
            while not stop.is_set():
                try:
                    p=subprocess.Popen(["hcitool","-i",self.dev,"lescan","--duplicates","--passive"],
                                       stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
                    self.emit("log",UNK,"ble: hcitool fallback (deprecated, no rssi)")
                    for line in p.stdout:
                        if stop.is_set(): break
                        m=re.match(r"([0-9A-F:]{17})\s+(.*)",line.strip())
                        if m: self._rec(m.group(1).lower(),-70,ssid=m.group(2).strip())
                except Exception as ex: self.emit("log",MED,f"hcitool failed: {ex}")
            return
        self.emit("log",MED,"bt: no working scan path"); self.emit("dead","bt",None)

DEMO_NAMES=["Flock-3f2a","Cell 41022 / 0x1A3","PD-MDT-117","Axis-00412","DIRECT-7x-Apple",
 "Uconnect-2210","Eagle-FD-04","HOME-4C21","NETGEAR73","Tesla Model 3","Ring-9a2c",
 "Garmin-Dash","Sierra-Wireless","hp-print-4f","WatchGuard-AP","Vantrue-70"]
DEMO_MACS=["e4:aa:5d:3f:2a:11","00:a0:57:1a:3c:22","b4:0f:3b:11:70:33","ac:cc:8e:00:41:24",
 "3c:2a:f4:7d:01:55","00:1e:ca:22:10:66","00:1a:3f:04:fd:77","a0:40:a0:4c:21:88",
 "20:4e:7f:73:11:99","c8:3f:26:aa:12:01","54:e0:19:9a:2c:02","00:0d:28:44:33:03"]

class Demo:
    def __init__(self,store,cls,emit): self.store,self.cls,self.emit=store,cls,emit; self.k=0
    def run(self,stop):
        self.emit("log",UNK,"capture: demo generator")
        e=self.store.upsert(ip_mac("192.168.1.1"),-42,src="eth",ip="192.168.1.1",
                            depth=1,model="Archer AX21",ble={"router":True})
        if e: self.cls.run(e)
        while not stop.is_set():
            self.k+=1
            nm=random.choice(DEMO_NAMES)
            mac=DEMO_MACS[abs(hash(nm))%len(DEMO_MACS)]
            if self.k%11==0:
                mac=":".join(f"{random.randint(0,255):02x}" for _ in range(6))
                mac=mac[0]+"2"+mac[2:]; nm=""
            base=-52-random.random()*44
            if self.k%23==0: base+=12
            e=self.store.upsert(mac,base,src=random.choice(["wifi","wifi","ble"]),ssid=nm)
            if e:
                e.depth=random.choice([1,1,1,2,2,3]); self.cls.run(e)
            time.sleep(0.5)

class Walker:
    """Works every contact over: SA-spoof on radio, service probe and peer
    interrogation on wire, full press over bluetooth.

    Wired hosts get two different verbs.  Depth 1 is asked what it exposes.
    Depth 2 and beyond is asked who it can see, and whatever it names is promoted
    a hop deeper, so the walk grows outward instead of stopping at the router's
    first ring.  Unanswered devices jump the queue and get a shorter cooldown.
    """
    ASKABLE = ("open-ap","client","wpa2","managed","wired","ble","bt")
    def __init__(self,store,cfg,inj,ethp,btp,emit):
        self.store,self.cfg,self.inj,self.ethp,self.btp,self.emit=store,cfg,inj,ethp,btp,emit
    def run(self,stop):
        have_inj=bool(self.inj and self.inj.open())
        self.emit("log",UNK,"asker: "+("sa-spoof + service probe + peer walk + bt press" if have_inj
                                        else "service probe + peer walk + bt press (no injection)"))
        if not have_inj and not self.ethp and not self.btp:
            self.emit("log",MED,"asker idle: no injection, no wired path, no bt"); return
        asked={}; self.idle=0
        while not stop.is_set():
            time.sleep(0.5)
            base=self.cfg["ask_cooldown"]
            def cd_for(e):
                return max(4,base//3) if e.replied==0 else base
            with self.store.lock:
                cand=[e for e in self.store.ents.values()
                      if e.consent in self.ASKABLE and e.depth<=self.cfg["max_depth"]
                      and now()-e.last<300 and now()-asked.get(e.mac,0)>cd_for(e)]
            if not cand:
                self.idle+=1
                if self.idle%40==0:
                    by={}
                    for x in self.store.ents.values(): by[x.consent]=by.get(x.consent,0)+1
                    self.emit("log",MED,"asker idle: "+(", ".join(f"{k}={v}" for k,v in by.items()) or "no contacts"))
            else:
                self.idle=0
            # silent first, then shallow, then loud
            cand.sort(key=lambda e:(e.replied,e.depth,-e.rssi))
            batch=8 if self.cfg["force"]>=2 else 4
            for e in cand[:batch]:
                if stop.is_set(): break
                asked[e.mac]=now()
                with self.store.lock:
                    e.asks+=1; self.store.nasks+=1
                try:
                    if e.src=="eth" and self.ethp and e.ip:
                        if e.ble.get("router"): self.ethp.reprobe_router()
                        elif e.depth>=2: self.ethp.ask_peer(e)
                        else: self.ethp.ask_host(e)
                    elif e.src in ("ble","bt") and self.btp:
                        if e.ble.get("adapter"): self.btp.reprobe_adapter()
                        else: self.btp.ask_device(e)
                    elif have_inj and e.src=="wifi":
                        self.spoof(e)
                    else:
                        self.store.ask(e.mac,"NO REPLY",f"{e.name[:20]}: no path to press")
                except Exception:
                    logerr("walker ask")
                    self.store.ask(e.mac,"NO REPLY",f"{e.name[:20]}: press error (errors.log)")
        if self.inj: self.inj.close()
    def spoof(self, e):
        who=f"{e.name[:20]} ({e.mac})"
        self.store.ask(e.mac,"ASKING",f"press {who} via SA-spoof: anything near you?")
        t0=now()
        tries=2 if self.cfg["force"]>=2 else 1
        ok=False
        for _ in range(tries):
            if self.inj.probe_as(e.mac,(e.ssid or "")[:32].encode()): ok=True
            time.sleep(self.cfg["dwell"]/1000)
        if not ok:
            self.store.ask(e.mac,"NO REPLY",f"{who}: injection refused"); return
        heard=[]
        with self.store.lock:
            for n in self.store.ents.values():
                if n.mac==e.mac or n.muted or n.src!="wifi": continue
                if n.last>t0: heard.append(n)
        d=min(self.cfg["max_depth"],e.depth+1); placed=0
        for n in heard[:24]:
            ne,deepened=self.store.place(n.mac,d,e.mac)
            if deepened: placed+=1
        if heard:
            with self.store.lock: e.replied+=1
            self.store.hops+=placed
            self.store.ask(e.mac,"REPLY",
                f"{who}: {len(heard)} device(s) answered during the window, "
                f"{placed} re-homed under it")
        else:
            self.store.ask(e.mac,"REPLY",f"{who}: nothing answered in range")

class App:
    def __init__(self,root,cfg,demo=False):
        self.root,self.cfg=root,cfg
        self.store=Store(); self.cls=Classifier(cfg)
        self.q=queue.Queue(); self.stop=threading.Event()
        self.running=False; self.forced_demo=demo; self.demo=False
        self.sel=None; self.page="sweep"; self.angle=0.0; self.filter=""
        self.msg="ready"; self.msg_col=COL["cyan"]; self.msg_t=0
        self.ticks=0; self.frame=0; self.active=0; self.armed=()
        self.tpx=0.0; self.tpy=0.0; self.tscale=1.0; self._drag=None
        self.mode_var=tk.StringVar(value=cfg.get("mode","all"))
        self.wifi=[]; self.bt=[]; self.eth=[]; self.threads=[]
        self.bt_paths={}; self.bt_src={}; self.ent_iid={}
        self._last=time.perf_counter(); self.last_bt=now()
        self.build(); self.scan_hw()
        self.root.after(100,self.drain); self.root.after(250,self.data_tick)
        self.root.protocol("WM_DELETE_WINDOW",self.quit)
        self.root.after(350,self.boot)
        self.animate()
        if os.geteuid()!=0: self.log(MED,"not root - sudo for monitor mode and raw BT")

    def build(self):
        r=self.root
        r.title("WARDEN — counter-surveillance")
        r.configure(bg=COL["bg"]); r.geometry("1360x860"); r.minsize(1080,680)
        m=tk.Menu(r,bg=COL["panel"],fg=COL["txt"],activebackground=COL["g2"],
                  activeforeground=COL["white"],tearoff=0)
        f=tk.Menu(m,tearoff=0,bg=COL["panel"],fg=COL["txt"],activebackground=COL["g2"])
        f.add_command(label="Export JSON / CSV…",command=self.export)
        f.add_separator(); f.add_command(label="Quit",command=self.quit)
        m.add_cascade(label="File",menu=f)
        s=tk.Menu(m,tearoff=0,bg=COL["panel"],fg=COL["txt"],activebackground=COL["g2"])
        s.add_command(label="Start",command=self.start); s.add_command(label="Stop",command=self.stop_scan)
        s.add_separator(); s.add_command(label="Rescan hardware",command=self.scan_hw)
        m.add_cascade(label="Scan",menu=s)
        h=tk.Menu(m,tearoff=0,bg=COL["panel"],fg=COL["txt"],activebackground=COL["g2"])
        h.add_command(label="Key map",command=self.help_dialog); m.add_cascade(label="Help",menu=h)
        r.config(menu=m)

        top=tk.Frame(r,bg=COL["panel"],height=56); top.pack(fill="x",side="top"); top.pack_propagate(False)
        tk.Label(top,text="WARDEN",bg=COL["panel"],fg=COL["g"],font=FONT_T).pack(side="left",padx=(14,8))
        tk.Label(top,text="COUNTER-SURVEILLANCE",bg=COL["panel"],fg=COL["dim"],
                 font=("DejaVu Sans",7,"bold")).pack(side="left",pady=(12,0))
        self.dot=tk.Label(top,text="●",bg=COL["panel"],fg=COL["dim"],font=("DejaVu Sans",13))
        self.dot.pack(side="left",padx=(14,4))
        self.state_lbl=tk.Label(top,text="IDLE",bg=COL["panel"],fg=COL["dim"],font=FONT_B)
        self.state_lbl.pack(side="left")
        self.clock=tk.Label(top,text="",bg=COL["panel"],fg=COL["dim"],font=FONT); self.clock.pack(side="right",padx=12)
        self.btn=tk.Button(top,text="START",command=self.toggle,bg=COL["g"],fg=COL["bg"],
                           relief="flat",font=FONT_B,width=9,activebackground=COL["white"])
        self.btn.pack(side="right",padx=12)
        seg=tk.Frame(top,bg=COL["panel2"]); seg.pack(side="right",padx=(0,10),pady=14)
        self.seg={}
        for key in ("bt","wifi","eth","all"):
            b=tk.Button(seg,text=MODE_LABEL[key],command=lambda k=key:self.set_mode(k),
                        bg=COL["panel2"],fg=COL["dim"],relief="flat",
                        font=("DejaVu Sans",7,"bold"),width=6,activebackground=COL["g2"])
            b.pack(side="left"); self.seg[key]=b
        tk.Label(top,text="SCAN",bg=COL["panel"],fg=COL["dim"],font=FONT).pack(side="right",padx=(0,6))
        self.iface_var=tk.StringVar()
        self.combo=ttk.Combobox(top,textvariable=self.iface_var,width=15,state="readonly",font=FONT)
        self.combo.pack(side="right",padx=4,pady=14)
        tk.Button(top,text="⟳",command=self.scan_hw,bg=COL["panel2"],fg=COL["g"],
                  relief="flat",font=FONT_B,width=3).pack(side="right")
        tk.Label(top,text="IFACE",bg=COL["panel"],fg=COL["dim"],font=FONT).pack(side="right",padx=(0,4))

        body=tk.Frame(r,bg=COL["bg"]); body.pack(fill="both",expand=True)
        self.rail=tk.Frame(body,bg=COL["panel"],width=188); self.rail.pack(fill="y",side="left")
        self.rail.pack_propagate(False)
        self.nav={}
        for key,label,hot in NAV:
            row=tk.Frame(self.rail,bg=COL["panel"]); row.pack(fill="x")
            b=tk.Label(row,text=label,bg=COL["panel"],fg=COL["dim"],font=FONT,anchor="w",padx=14,pady=7)
            b.pack(side="left",fill="x",expand=True)
            k=tk.Label(row,text=hot,bg=COL["panel"],fg="#2f2f2f",font=FONT_XS,padx=10)
            k.pack(side="right")
            for w in (row,b,k): w.bind("<Button-1>",lambda e,kk=key:self.go(kk))
            b.bind("<Enter>",lambda e,w=b,k2=k:w.config(bg=COL["panel2"]))
            b.bind("<Leave>",lambda e,w=b,k2=k,w2=key:w.config(bg=COL["g2"] if self.page==w2 else COL["panel"]))
            self.nav[key]=b
        tk.Frame(self.rail,bg=COL["line"],height=1).pack(fill="x",pady=8)
        self.rail_stats=tk.Label(self.rail,text="",bg=COL["panel"],fg=COL["dim"],font=FONT,
                                 justify="left",anchor="w",padx=14); self.rail_stats.pack(fill="x")
        self.rail_hw=tk.Label(self.rail,text="",bg=COL["panel"],fg=COL["dim"],font=FONT_XS,
                              justify="left",anchor="w",padx=14,wraplength=160); self.rail_hw.pack(fill="x",pady=(8,0))

        self.right=tk.Frame(body,bg=COL["panel"],width=330); self.right.pack(fill="y",side="right")
        self.right.pack_propagate(False)
        self.build_inspector(self.right)

        self.pages=tk.Frame(body,bg=COL["bg"]); self.pages.pack(fill="both",expand=True)
        self.frames={}
        for k in ("sweep","topo","ents","trace","asks","log","cfg"):
            fr=tk.Frame(self.pages,bg=COL["bg"]); fr.place(relx=0,rely=0,relwidth=1,relheight=1)
            self.frames[k]=fr
        self.build_sweep(self.frames["sweep"]); self.build_topo(self.frames["topo"])
        self.build_ents(self.frames["ents"]); self.build_trace(self.frames["trace"])
        self.build_asks(self.frames["asks"]); self.build_log(self.frames["log"])
        self.build_cfg(self.frames["cfg"])

        bar=tk.Frame(r,bg=COL["panel"],height=26); bar.pack(fill="x",side="bottom"); bar.pack_propagate(False)
        self.chips={}
        for t in (HIGH,UNK,MED,LOW):
            l=tk.Label(bar,text=f"{TIER_MARK[t].strip() or '·'} {t} 0",bg=COL["panel"],
                       fg=TIER_COL[t],font=FONT_B); l.pack(side="left",padx=(10,0)); self.chips[t]=l
        self.armed_lbl=tk.Label(bar,text="",bg=COL["panel"],fg=COL["dim"],font=FONT)
        self.armed_lbl.pack(side="left",padx=14)
        self.msg_lbl=tk.Label(bar,text="",bg=COL["panel"],fg=COL["cyan"],font=FONT,anchor="e")
        self.msg_lbl.pack(side="right",padx=10)
        self.go("sweep")

    def build_sweep(self,f):
        wrap=tk.Frame(f,bg=COL["bg"]); wrap.pack(fill="both",expand=True,padx=10,pady=10)
        head=tk.Frame(wrap,bg=COL["bg"]); head.pack(fill="x")
        tk.Label(head,text="RADAR",bg=COL["bg"],fg=COL["g"],font=FONT_H).pack(side="left")
        tk.Label(head,text="bearing inferred · 2.4 + 5 GHz · square = wired · circle = radio",
                 bg=COL["bg"],fg=COL["dim"],font=FONT).pack(side="left",padx=8)
        self.radar=tk.Canvas(wrap,bg="#000000",highlightthickness=1,highlightbackground=COL["line"])
        self.radar.pack(fill="both",expand=True,pady=(6,6))
        self.radar.bind("<Button-1>",self.pick_blip)
        self.radar.bind("<Configure>",lambda e:self.safe(self.radar_static))
        self.near=self.make_tree(wrap,height=6)
        self.near.pack(fill="x",pady=(0,2))

    def build_topo(self,f):
        head=tk.Frame(f,bg=COL["bg"]); head.pack(fill="x",padx=10,pady=(10,0))
        tk.Label(head,text="RELAY WALK",bg=COL["bg"],fg=COL["g"],font=FONT_H).pack(side="left")
        tk.Label(head,text="wheel = zoom · drag = pan · click = select",
                 bg=COL["bg"],fg=COL["dim"],font=FONT).pack(side="left",padx=8)
        tk.Button(head,text="FIT",command=self.topo_fit,bg=COL["panel2"],fg=COL["g"],
                  relief="flat",font=("DejaVu Sans",7,"bold")).pack(side="right",padx=(0,10))
        tk.Label(head,text="DEPTH",bg=COL["bg"],fg=COL["dim"],font=FONT).pack(side="right",padx=(0,4))
        self.depth_var=tk.IntVar(value=self.cfg["max_depth"])
        tk.Spinbox(head,from_=1,to=6,textvariable=self.depth_var,width=3,command=self.set_depth,
                   bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT).pack(side="right",padx=(0,10))
        self.topo=tk.Canvas(f,bg="#000000",highlightthickness=1,highlightbackground=COL["line"])
        self.topo.pack(fill="both",expand=True,padx=10,pady=(10,4))
        self.topo.bind("<Configure>",lambda e:self.safe(self.redraw_topo))
        self.topo.bind("<ButtonPress-1>",self.topo_press)
        self.topo.bind("<B1-Motion>",self.topo_drag)
        self.topo.bind("<ButtonRelease-1>",self.topo_release)
        self.topo.bind("<MouseWheel>",lambda e:self.topo_zoom(e,1 if e.delta>0 else -1))
        self.topo.bind("<Button-4>",lambda e:self.topo_zoom(e,1))
        self.topo.bind("<Button-5>",lambda e:self.topo_zoom(e,-1))
        leg=tk.Frame(f,bg=COL["bg"]); leg.pack(fill="x",padx=12,pady=(0,8))
        for txt,colr in (("bluetooth","#4da3ff"),("wifi","#ffffff"),("wired","#8f8f8f")):
            tk.Frame(leg,bg=colr,height=2,width=22).pack(side="left",padx=(0,4),pady=6)
            tk.Label(leg,text=txt,bg=COL["bg"],fg=COL["dim"],font=FONT_XS).pack(side="left",padx=(0,12))

    def build_ents(self,f):
        head=tk.Frame(f,bg=COL["bg"]); head.pack(fill="x",padx=10,pady=(10,0))
        tk.Label(head,text="ENTITIES",bg=COL["bg"],fg=COL["g"],font=FONT_H).pack(side="left")
        self.fvar=tk.StringVar()
        e=tk.Entry(head,textvariable=self.fvar,bg=COL["panel2"],fg=COL["txt"],relief="flat",
                   insertbackground=COL["g"],font=FONT,width=26)
        e.pack(side="right",padx=4); e.bind("<KeyRelease>",lambda ev:self.safe(self.redraw_tables))
        tk.Label(head,text="filter",bg=COL["bg"],fg=COL["dim"],font=FONT).pack(side="right")
        self.ent_tree=self.make_tree(f,height=30)
        self.ent_tree.pack(fill="both",expand=True,padx=10,pady=10)

    def build_trace(self,f):
        tk.Label(f,text="HOP TRACE",bg=COL["bg"],fg=COL["g"],font=FONT_H).pack(anchor="w",padx=10,pady=(10,2))
        self.trace_txt=tk.Text(f,bg="#000000",fg=COL["txt"],font=FONT,relief="flat",
                               highlightthickness=1,highlightbackground=COL["line"],wrap="word")
        self.trace_txt.pack(fill="both",expand=True,padx=10,pady=(0,10))
        for t in (HIGH,UNK,MED,LOW): self.trace_txt.tag_configure(t,foreground=TIER_COL[t])
        self.trace_txt.tag_configure("ts",foreground=COL["dim"])

    def build_asks(self,f):
        head=tk.Frame(f,bg=COL["bg"]); head.pack(fill="x",padx=10,pady=(10,2))
        tk.Label(head,text="ASK LOG",bg=COL["bg"],fg=COL["g"],font=FONT_H).pack(side="left")
        tk.Label(head,text='every contact is worked over in its own identity until it talks',
                 bg=COL["bg"],fg=COL["dim"],font=FONT).pack(side="left",padx=8)
        self.ask_txt=tk.Text(f,bg="#000000",fg=COL["txt"],font=FONT,relief="flat",
                             highlightthickness=1,highlightbackground=COL["line"],wrap="word")
        self.ask_txt.pack(fill="both",expand=True,padx=10,pady=(0,10))
        for st,c in ASK_STATE.items(): self.ask_txt.tag_configure(st,foreground=c)
        self.ask_txt.tag_configure("ts",foreground=COL["dim"])

    def build_log(self,f):
        tk.Label(f,text="TIMELINE",bg=COL["bg"],fg=COL["g"],font=FONT_H).pack(anchor="w",padx=10,pady=(10,2))
        self.log_txt=tk.Text(f,bg="#000000",fg=COL["txt"],font=FONT,relief="flat",
                             highlightthickness=1,highlightbackground=COL["line"])
        self.log_txt.pack(fill="both",expand=True,padx=10,pady=(0,10))
        for t in (HIGH,UNK,MED,LOW): self.log_txt.tag_configure(t,foreground=TIER_COL[t])
        self.log_txt.tag_configure("ts",foreground=COL["dim"])

    def build_cfg(self,f):
        box=tk.Frame(f,bg=COL["bg"]); box.pack(fill="both",expand=True,padx=14,pady=14)
        tk.Label(box,text="SETTINGS",bg=COL["bg"],fg=COL["g"],font=FONT_H).grid(row=0,column=0,sticky="w",pady=(0,8))
        r=1
        def row(label,widget):
            nonlocal r
            tk.Label(box,text=label,bg=COL["bg"],fg=COL["txt"],font=FONT).grid(row=r,column=0,sticky="w",pady=5)
            widget.grid(row=r,column=1,sticky="w",padx=10); r+=1
        self.hw_lbl=tk.Label(box,text="",bg=COL["bg"],fg=COL["cyan"],font=FONT,justify="left",anchor="w")
        self.hw_lbl.grid(row=r,column=0,columnspan=2,sticky="w",pady=(0,10)); r+=1
        self.c_force=tk.IntVar(value=self.cfg["force"])
        row("Force level (1 polite - 3 full)",
            tk.Spinbox(box,from_=1,to=3,textvariable=self.c_force,width=8,
                       bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT))
        self.c_dwell=tk.IntVar(value=self.cfg["dwell"])
        row("Dwell per channel (ms)",tk.Spinbox(box,from_=40,to=2000,increment=10,textvariable=self.c_dwell,
            width=8,bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT))
        self.c_chans=tk.StringVar(value=",".join(map(str,self.cfg["channels"])))
        row("Channel set (blank = all)",tk.Entry(box,textvariable=self.c_chans,width=34,bg=COL["panel2"],
            fg=COL["g"],relief="flat",font=FONT,insertbackground=COL["g"]))
        self.c_cd=tk.IntVar(value=self.cfg["ask_cooldown"])
        row("Re-ask cooldown (s)",tk.Spinbox(box,from_=5,to=180,increment=5,textvariable=self.c_cd,
            width=8,bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT))
        self.c_fps=tk.IntVar(value=self.cfg["fps"])
        row("Render FPS",tk.Spinbox(box,from_=30,to=240,increment=30,textvariable=self.c_fps,
            width=8,bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT))
        self.c_eth=tk.StringVar(value=self.cfg["eth_iface"])
        row("Ethernet interface",tk.Entry(box,textvariable=self.c_eth,width=12,bg=COL["panel2"],
            fg=COL["g"],relief="flat",font=FONT,insertbackground=COL["g"]))
        self.c_eint=tk.IntVar(value=self.cfg["eth_interval"])
        row("Ethernet re-probe (s)",tk.Spinbox(box,from_=30,to=600,increment=15,textvariable=self.c_eint,
            width=8,bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT))
        self.c_ble=tk.StringVar(value=self.cfg["ble"])
        row("BT adapter (hciN)",tk.Entry(box,textvariable=self.c_ble,width=10,bg=COL["panel2"],
            fg=COL["g"],relief="flat",font=FONT,insertbackground=COL["g"]))
        self.c_bti=tk.IntVar(value=self.cfg["bt_interval"])
        row("BT re-probe (s)",tk.Spinbox(box,from_=15,to=600,increment=15,textvariable=self.c_bti,
            width=8,bg=COL["panel2"],fg=COL["g"],relief="flat",font=FONT))
        self.c_fire=tk.BooleanVar(value=self.cfg["fire_high"])
        row("Fire & EMS count as HIGH",tk.Checkbutton(box,variable=self.c_fire,bg=COL["bg"],
            activebackground=COL["bg"],selectcolor=COL["panel2"],fg=COL["g"]))
        tk.Button(box,text="APPLY",command=self.apply_cfg,bg=COL["g"],fg=COL["bg"],
                  relief="flat",font=FONT_B,width=12).grid(row=r,column=0,sticky="w",pady=14)
        tk.Button(box,text="REBUILD SIDECAR",command=self.rebuild,bg=COL["panel2"],fg=COL["g"],
                  relief="flat",font=FONT_B).grid(row=r,column=1,sticky="w")

    def make_tree(self,parent,height=10):
        cols=("tier","name","sig","rssi","dist","hop","asks","labels")
        t=ttk.Treeview(parent,columns=cols,show="headings",height=height,selectmode="browse")
        st=ttk.Style(); st.theme_use("clam")
        st.configure("Treeview",background="#000000",fieldbackground="#000000",
                     foreground=COL["txt"],font=FONT,rowheight=20,borderwidth=0)
        st.configure("Treeview.Heading",background=COL["panel2"],foreground=COL["dim"],
                     font=("DejaVu Sans",8,"bold"),relief="flat")
        st.map("Treeview",background=[("selected",COL["g2"])],foreground=[("selected",COL["white"])])
        for c,txt,w,anch in (("tier","!",34,"center"),("name","CONTACT",280,"w"),("sig","SIG",58,"w"),
                             ("rssi","RSSI",56,"e"),("dist","DIST",62,"e"),("hop","HOP",42,"center"),
                             ("asks","ASK",44,"center"),("labels","TAGS",220,"w")):
            t.heading(c,text=txt); t.column(c,width=w,anchor=anch,stretch=(c in ("name","labels")))
        for tier in (HIGH,UNK,MED,LOW): t.tag_configure(tier,foreground=TIER_COL[tier])
        t.tag_configure("follow",background="#160c0e")
        t.tag_configure("stale",foreground="#3a3a3a")
        t.bind("<<TreeviewSelect>>",self.on_select)
        return t

    def build_inspector(self,parent):
        tk.Label(parent,text="INSPECTOR",bg=COL["panel"],fg=COL["dim"],font=FONT).pack(anchor="w",padx=12,pady=(12,0))
        self.i_name=tk.Label(parent,text="—",bg=COL["panel"],fg=COL["g"],font=FONT_B,
                             wraplength=290,justify="left",anchor="w"); self.i_name.pack(fill="x",padx=12,pady=(4,0))
        self.i_tags=tk.Label(parent,text="",bg=COL["panel"],fg=COL["dim"],font=("DejaVu Sans",8),
                             wraplength=290,justify="left",anchor="w"); self.i_tags.pack(fill="x",padx=12)
        self.i_tier=tk.Label(parent,text="",bg=COL["panel"],fg=COL["dim"],font=FONT_B); self.i_tier.pack(anchor="w",padx=12,pady=4)
        self.i_body=tk.Frame(parent,bg=COL["panel"]); self.i_body.pack(fill="x",padx=12)
        self.i_fields={}
        for k in ("mac","ip","vendor","model","rssi","distance","hop","asks","consent","first","last","hits","trend","svc"):
            rowf=tk.Frame(self.i_body,bg=COL["panel"]); rowf.pack(fill="x",pady=1)
            tk.Label(rowf,text=k.upper(),bg=COL["panel"],fg=COL["dim"],font=FONT_XS,width=9,anchor="w").pack(side="left")
            v=tk.Label(rowf,text="—",bg=COL["panel"],fg=COL["txt"],font=FONT,anchor="w",
                       wraplength=200,justify="left"); v.pack(side="left")
            self.i_fields[k]=v
        btns=tk.Frame(parent,bg=COL["panel"]); btns.pack(fill="x",padx=12,pady=8)
        for txt,cmd in (("MUTE",self.do_mute),("TRACK",self.do_track),("EXPORT",self.export)):
            tk.Button(btns,text=txt,command=cmd,bg=COL["panel2"],fg=COL["g"],relief="flat",
                      font=("DejaVu Sans",7,"bold"),width=7).pack(side="left",padx=(0,4))
        tk.Frame(parent,bg=COL["line"],height=1).pack(fill="x",padx=12,pady=6)
        tk.Label(parent,text="ALERT FEED",bg=COL["panel"],fg=COL["dim"],font=FONT).pack(anchor="w",padx=12)
        self.feed=tk.Frame(parent,bg=COL["panel"]); self.feed.pack(fill="both",expand=True,padx=8,pady=4)
        self.feed_rows=[]
        for _ in range(16):
            l=tk.Label(self.feed,text="",bg=COL["panel"],fg=COL["dim"],font=("DejaVu Sans",8),
                       anchor="w",justify="left",wraplength=310)
            l.pack(fill="x"); self.feed_rows.append(l)

    def safe(self,fn,*a):
        try: fn(*a)
        except Exception:
            logerr(getattr(fn,"__name__","?")); self.say("ui error (errors.log)",COL["orange"])

    def say(self,msg,col=None):
        self.msg=msg; self.msg_col=col or COL["cyan"]; self.msg_t=now()
        try: self.msg_lbl.config(text=msg[:60],fg=self.msg_col)
        except Exception: pass

    def _avail(self,k):
        if k=="bt": return bool(self.bt)
        if k=="wifi": return bool(self.wifi)
        if k=="eth": return bool(self.eth)
        return sum(bool(x) for x in (self.wifi,self.bt,self.eth))>=2

    def scan_hw(self):
        self.wifi=list_wifi(); self.eth=list_eth()
        self.adopt_bt(detect_bt(deep=True))
        self.combo["values"]=[f"{n}  [{t}]" for n,t in self.wifi]
        mon=[n for n,t in self.wifi if t=="monitor"]
        cur=self.iface_var.get()
        pref=self.cfg.get("iface","")
        if pref and not cur and pref in dict(self.wifi):
            self.iface_var.set(f"{pref}  [{dict(self.wifi)[pref]}]")
            cur=self.iface_var.get()
        if mon and (not cur or "[" not in cur): self.iface_var.set(f"{mon[0]}  [monitor]")
        elif self.wifi and not cur:
            n,t=self.wifi[0]; self.iface_var.set(f"{n}  [{t}]")
        if self.cur_iface(): self.cfg["iface"]=self.cur_iface()
        if not self.cfg["eth_iface"] and self.eth: self.cfg["eth_iface"]=self.eth[0]
        blocked=bt_blocked()
        if blocked and os.geteuid()==0:
            _run(["rfkill","unblock","bluetooth"],4); blocked=bt_blocked()
        wt=", ".join(f"{n}({t})" for n,t in self.wifi) or "none"
        btl=", ".join(f"{d}({self.bt_src.get(d,'?')})" for d,_ in self.bt) or "none"
        bstate=bt_state()
        if not self.bt and bstate!="active":
            btl=f"none (bluetoothd {bstate})"
            if os.geteuid()==0 and bstate in ("inactive","failed"):
                _run(["systemctl","start","bluetooth"],8); time.sleep(0.6)
                self.adopt_bt(detect_bt(deep=True))
                btl=", ".join(f"{d}({self.bt_src.get(d,'?')})" for d,_ in self.bt) or btl
        et=", ".join(self.eth) or "none"
        self.rail_hw.config(text=f"wifi: {wt}\neth: {et}\nbt: {btl}"+("\nbt rfkill BLOCKED" if blocked else ""))
        if hasattr(self,"hw_lbl"):
            self.hw_lbl.config(text=f"wifi adapters: {wt}\nethernet: {et}\nbluetooth adapters: {btl}\n"
                                    f"bands: 2.4 GHz 1-14 + 5 GHz\n"
                                    f"{'rfkill is blocking bluetooth' if blocked else ''}")
        self.set_mode(self.mode_var.get())

    def set_mode(self,k):
        if not self._avail(k):
            for cand in ("eth","wifi","bt","all"):
                if self._avail(cand): k=cand; break
            else: k="wifi"
        self.mode_var.set(k); self.cfg["mode"]=k; save_cfg(self.cfg)
        for kk,b in self.seg.items():
            avail=self._avail(kk)
            b.config(state="normal" if avail else "disabled",
                     bg=COL["g"] if kk==k else COL["panel2"],
                     fg=(COL["bg"] if kk==k else (COL["dim"] if avail else "#2b2b2b")))
        self.combo.config(state="readonly" if k in ("wifi","all") else "disabled")

    def boot(self):
        if self.forced_demo or not (self.wifi or self.bt or self.eth):
            self.demo=True; self.log(MED,"no hardware detected - demo mode"); self.start(); return
        if sum(bool(x) for x in (self.wifi,self.bt,self.eth))>=2: self.set_mode("all")
        elif self.eth: self.set_mode("eth")
        elif self.wifi: self.set_mode("wifi")
        else: self.set_mode("bt")
        self.start()

    def adopt_bt(self,det):
        self.bt=[(d["dev"],d["addr"]) for d in det]
        self.bt_paths={d["dev"]:d["path"] for d in det}
        self.bt_src={d["dev"]:d["src"] for d in det}
    def pick_bt(self):
        if self.cfg["ble"]: return self.cfg["ble"]
        # prefer an adapter that is actually powered
        for dev,_ in self.bt:
            if "true" in _proc(["busctl","--system","get-property","org.bluez",
                                self.bt_paths.get(dev,"/org/bluez/"+dev),
                                "org.bluez.Adapter1","Powered"],4)[1]:
                return dev
        if self.bt: return self.bt[0][0]
        det=detect_bt(deep=True)
        if det: self.adopt_bt(det); return self.bt[0][0]
        return ""
    def cur_iface(self): return self.iface_var.get().split("  [")[0].strip()
    def cur_eth(self): return self.cfg["eth_iface"] or (self.eth[0] if self.eth else "")
    def toggle(self): self.stop_scan() if self.running else self.start()

    def start(self):
        if self.running: return
        self.running=True
        self.btn.config(text="STOP",bg=COL["red"],activebackground=COL["red"])
        self.dot.config(fg=COL["red"]); self.state_lbl.config(text="SCANNING",fg=COL["red"])
        self.stop.clear()
        threading.Thread(target=self._prepare,args=(self.mode_var.get(),),daemon=True).start()

    def _prepare(self,mode):
        if self.demo or self.forced_demo:
            self.emit("go",dict(srcs=("demo",),iface="",eth="",wifi="",bt=""),None); return
        want=WANT.get(mode,(mode,))
        ok=[]; iface=""; eth=""; wifi_kind=""; btdev=""
        if "eth" in want:
            eth=self.cur_eth()
            try:
                validate_iface(eth)
                gw=gateway_of(eth)
                if not gw: raise CapError(f"no default gateway on {eth}")
                ok.append("eth"); self.emit("log",UNK,f"eth armed: {eth} via {gw}")
            except CapError as ex: self.emit("log",MED,f"eth skipped: {ex}")
        if "wifi" in want:
            try:
                cand=self.cur_iface(); validate_iface(cand)
                kinds=dict(list_wifi())
                if kinds.get(cand)=="monitor":
                    iface=cand; wifi_kind="monitor"
                else:
                    try:
                        iface=create_monitor(cand); wifi_kind="monitor"
                        self.iface_var.set(f"{iface}  [monitor]")
                        self.emit("log",UNK,f"monitor interface up: {iface}")
                    except CapError as ex:
                        iface=cand; wifi_kind="managed"
                        self.emit("log",MED,"monitor unavailable - managed fallback")
                ok.append("wifi")
            except CapError as ex: self.emit("log",MED,f"wifi skipped: {ex}")
        if "bt" in want:
            if os.geteuid()==0:
                _run(["rfkill","unblock","bluetooth"],4)
                if bt_state()!="active":
                    _run(["systemctl","start","bluetooth"],8); time.sleep(0.5)
            if not self.bt: self.adopt_bt(detect_bt(deep=True))
            try:
                btdev=self.pick_bt(); validate_bt(btdev)
                ok.append("bt")
                self.emit("log",UNK,f"bt armed: {btdev} via {self.bt_src.get(btdev,'auto')}")
            except CapError as ex:
                self.emit("log",MED,f"bt skipped: {ex} (bluetoothd {bt_state()}, "
                                    f"rfkill {'blocked' if bt_blocked() else 'clear'})")
        if not self.running: return
        if not ok:
            self.emit("log",HIGH,"no usable source"); self.emit("prep_fail",None,None); return
        self.emit("go",dict(srcs=tuple(ok),iface=iface,eth=eth,wifi=wifi_kind,bt=btdev),None)

    def _spawn(self,spec):
        srcs=spec["srcs"]; self.threads=[]; self.armed=srcs; emit=self.emit
        if srcs==("demo",):
            self.demo=True
            self.threads.append(threading.Thread(target=Demo(self.store,self.cls,emit).run,args=(self.stop,),daemon=True))
        else:
            self.demo=False
            ethp=None; inj=None; btp=None
            if "eth" in srcs:
                ethp=EthProbe(spec["eth"],self.store,self.cfg,self.cls,emit)
                self.threads.append(threading.Thread(target=ethp.run,args=(self.stop,),daemon=True))
            if "wifi" in srcs:
                if spec["wifi"]=="monitor":
                    inj=Injector(spec["iface"])
                    side=None if os.environ.get("WARDEN_NO_SIDECAR") else build_sidecar()
                    cap=(RustPump(side,spec["iface"],self.cfg,self.store,self.cls,emit) if side
                         else PyCapture(spec["iface"],self.store,self.cfg,self.cls,emit))
                    self.threads.append(threading.Thread(target=cap.run,args=(self.stop,),daemon=True))
                else:
                    self.threads.append(threading.Thread(
                        target=ManagedScan(spec["iface"],self.store,self.cfg,self.cls,emit).run,args=(self.stop,),daemon=True))
            if "bt" in srcs:
                dev=spec.get("bt") or self.pick_bt()
                try:
                    validate_bt(dev)
                    btp=BtProbe(dev,self.bt_paths.get(dev,""),self.store,self.cfg,self.cls,emit)
                    self.threads.append(threading.Thread(target=btp.run,args=(self.stop,),daemon=True))
                except CapError as ex:
                    self.emit("log",MED,f"bt spawn skipped: {ex}")
            self.have_inj=bool(inj)
            if ethp or inj or btp:
                self.threads.append(threading.Thread(
                    target=Walker(self.store,self.cfg,inj,ethp,btp,emit).run,args=(self.stop,),daemon=True))
        self.active=len(self.threads)
        for t in self.threads: t.start()
        label=",".join(self.armed)
        self.armed_lbl.config(text="armed: "+label,fg=COL["cyan"])
        self.log(UNK,"armed: "+label)
        self.say("armed: "+label)

    def stop_scan(self):
        self.stop.set(); self.running=False; self.active=0; self.armed=()
        self.btn.config(text="START",bg=COL["g"],activebackground=COL["white"])
        self.dot.config(fg=COL["dim"]); self.state_lbl.config(text="IDLE",fg=COL["dim"])
        self.armed_lbl.config(text="")

    def emit(self,kind,a,b): self.q.put((kind,a,b))

    def drain(self):
        try:
            while True:
                kind,a,b=self.q.get_nowait()
                if kind=="log": self.log(a,b)
                elif kind=="go": self._spawn(a)
                elif kind=="dead" and self.running:
                    self.active=max(0,self.active-1)
                    self.log(MED,f"{a or 'source'} ended ({self.active} left)")
                    self.say(f"{a or 'source'} ended",COL["orange"])
                    if self.active<=0: self._fallback()
                elif kind=="prep_fail" and self.running: self._fallback()
        except queue.Empty: pass
        except Exception: logerr("drain")
        self.root.after(100,self.drain)

    def _fallback(self):
        self.stop_scan()
        alt=[s for s in ("eth","wifi","bt") if self._avail(s)]
        if alt:
            self.set_mode(alt[0]); self.log(MED,f"retrying {alt[0].upper()}-only")
            self.root.after(250,self.start)
        else:
            self.demo=True; self.log(MED,"demo fallback"); self.root.after(250,self.start)

    def animate(self):
        t=time.perf_counter(); dt=min(0.25,t-self._last); self._last=t
        try:
            if self.running and self.page=="sweep":
                self.frame+=1
                self.angle=(self.angle + SPIN_DPS*dt) % 360.0
                self.paint_sweep()
                if self.frame%4==0: self.paint_blips()
            elif self.running and self.page=="topo" and self.frame%8==0:
                self.frame+=1; self.redraw_topo()
            else:
                self.frame+=1
        except Exception: logerr("animate")
        try: ms=max(4,int(1000/max(30,min(240,self.cfg.get("fps",120)))))
        except Exception: ms=8
        self.root.after(ms,self.animate)

    def data_tick(self):
        try:
            if self.running:
                self.ticks+=1
                self.clock.config(text=time.strftime("%H:%M:%S"))
                if "bt" in self.armed and now()-self.last_bt>25:
                    self.last_bt=now()
                    self.log(MED,"bt: no activity 25s - check rfkill / other scanner")
                if self.ticks%240==0: self.store.save()
                if self.ticks%3==0:
                    self.redraw_tables(); self.redraw_feed(); self.redraw_stats()
                    if self.page=="trace": self.redraw_trace()
                    if self.page=="asks": self.redraw_asks()
                    if self.page=="log": self.redraw_log()
            if self.msg and now()-self.msg_t>8:
                self.msg=""; self.msg_lbl.config(text="")
        except Exception: logerr("data_tick")
        self.root.after(250,self.data_tick)

    # ---------- radar
    def radar_static(self):
        cv=self.radar; w=cv.winfo_width(); h=cv.winfo_height()
        if w<40 or h<40: return
        cv.delete("static"); cv.delete("dyn"); cv.delete("sweep"); cv.delete("blip")
        cx,cy=w//2,h//2; rad=max(24,min(h//2-10,w//2-10))
        self._rad=(cx,cy,rad)
        for frac in (0.34,0.67,1.0):
            r=rad*frac; cv.create_oval(cx-r,cy-r,cx+r,cy+r,outline=COL["line"],dash=(2,5),tags="static")
        for a in range(0,360,30):
            cv.create_line(cx,cy,cx+math.sin(math.radians(a))*rad,cy-math.cos(math.radians(a))*rad,
                           fill=COL["line"],tags="static")
        cv.create_oval(cx-3,cy-3,cx+3,cy+3,fill=COL["g"],outline="",tags="static")
        cv.create_text(cx,cy+15,text="YOU",fill=COL["dim"],font=FONT_XS,tags="static")
        cv.create_text(10,10,text="RADAR · BEARING INFERRED",fill=COL["dim"],font=FONT_XS,
                       anchor="nw",tags="static")
        self.paint_sweep(); self.paint_blips()

    def paint_sweep(self):
        cv=self.radar
        if not hasattr(self,"_rad"): return
        cx,cy,rad=self._rad
        cv.delete("sweep")
        cv.create_line(cx,cy,cx+math.sin(math.radians(self.angle))*rad,
                       cy-math.cos(math.radians(self.angle))*rad,fill=COL["g2"],tags="sweep")

    def paint_blips(self):
        cv=self.radar
        if not hasattr(self,"_rad"): return
        cx,cy,rad=self._rad
        cv.delete("blip")
        rows=self.rows()
        if not rows:
            cv.create_text(cx,cy+rad-14,text="scanning — awaiting contacts" if self.running
                           else "no contacts — press START",fill=COL["dim"],font=FONT_XS,tags="blip")
        for e in rows[:110]:
            a=math.radians(e.bearing)
            rr=rad*0.16 if e.src=="eth" else clamp(math.log10(max(e.dist,1)+1)/2.7*rad,3,rad)
            x=cx+math.sin(a)*rr; y=cy-math.cos(a)*rr
            col=TIER_COL[e.tier]; sz=4 if e.tier==HIGH else 3
            if e.src=="eth":
                cv.create_rectangle(x-sz,y-sz,x+sz,y+sz,fill=col,outline="",tags=("blip",e.mac))
            elif e.src in ("ble","bt"):
                cv.create_oval(x-sz,y-sz,x+sz,y+sz,fill=col,outline=COL["bt"],tags=("blip",e.mac))
            else:
                cv.create_oval(x-sz,y-sz,x+sz,y+sz,fill=col,outline="",tags=("blip",e.mac))
            if e.tier==HIGH and (e.src=="eth" or e.dist<30):
                cv.create_text(x+8,y-6,text=f"{e.name[:14]} {e.dist_txt}",fill=col,
                               font=FONT_XS,anchor="w",tags="blip")

    # ---------- topology transform
    def topo_fit(self):
        self.tpx=self.tpy=0.0; self.tscale=1.0; self.redraw_topo()

    def topo_press(self,ev):
        self._drag=(ev.x,ev.y,self.tpx,self.tpy); self._moved=0

    def topo_drag(self,ev):
        if not self._drag: return
        x0,y0,px,py=self._drag
        self._moved=max(self._moved,abs(ev.x-x0)+abs(ev.y-y0))
        self.tpx=px+(ev.x-x0); self.tpy=py+(ev.y-y0)
        self.redraw_topo()

    def topo_release(self,ev):
        if self._drag and getattr(self,"_moved",0)<5: self.pick_topo(ev)
        self._drag=None

    def topo_zoom(self,ev,f):
        cv=self.topo; w=cv.winfo_width(); h=cv.winfo_height()
        if w<40: return
        cx,cy=w//2,h//2
        old=self.tscale; new=clamp(old*(1.18 if f>0 else 1/1.18),0.2,4.0)
        wx=(ev.x-cx-self.tpx)/old; wy=(ev.y-cy-self.tpy)/old
        self.tscale=new
        self.tpx=ev.x-cx-wx*new; self.tpy=ev.y-cy-wy*new
        self.redraw_topo()

    def redraw_topo(self):
        cv=self.topo; w=cv.winfo_width(); h=cv.winfo_height()
        if w<80 or h<80: return
        cv.delete("all")
        cx,cy=w//2,h//2; s=self.tscale
        def to(wx,wy): return cx+self.tpx+wx*s, cy+self.tpy+wy*s
        step=max(150,190*s)
        cv.create_text(10,10,text=f"DEPTH 0-{self.cfg['max_depth']} · {self.store.hops} probes · "
                                  f"zoom {s:.2f}x",fill=COL["dim"],font=FONT_XS,anchor="nw")
        rows=self.rows(); lanes=defaultdict(list); pos={}
        for e in rows: lanes[min(e.depth,self.cfg["max_depth"])].append(e)
        for d,items in lanes.items():
            for i,e in enumerate(sorted(items,key=lambda z:-z.rssi)[:14]):
                wy=(i-(len(items)-1)/2)*max(30,46*s)
                pos[e.mac]=(d*step,wy)
        ox,oy=to(0,0)
        cv.create_oval(ox-7,oy-7,ox+7,oy+7,outline=COL["g"],fill=COL["g"])
        cv.create_text(ox,oy+18,text="YOU",fill=COL["dim"],font=FONT_XS)
        for e in rows:
            if e.mac not in pos: continue
            wx,wy=pos[e.mac]
            if e.parent in pos:
                p=pos[e.parent]
            else:
                p=(0,0)
            x1,y1=to(*p); x2,y2=to(wx,wy)
            cv.create_line(x1,y1,x2,y2,fill=edge_col(e),width=1,
                           dash=() if e.parent in pos else (3,4))
        for e in rows:
            if e.mac not in pos: continue
            x,y=to(*pos[e.mac]); col=TIER_COL[e.tier]
            cv.create_oval(x-5,y-5,x+5,y+5,fill=col,outline=edge_col(e),tags=("node",e.mac))
            if s>0.55:
                anchor="w" if pos[e.mac][0]>=0 else "e"
                dx=10 if anchor=="w" else -10
                cv.create_text(x+dx,y,text=e.name[:22],fill=col,font=FONT_XS,anchor=anchor)
                cv.create_text(x+dx,y+9,text=CONSENT.get(e.consent,"-"),fill=COL["dim"],
                               font=("DejaVu Sans",6),anchor=anchor)

    def rows(self,all_=False):
        with self.store.lock:
            live=list(self.store.ents.values()) if all_ else list(self.store.live())
        if self.filter:
            f=self.filter.lower()
            live=[e for e in live if f in e.name.lower() or f in e.mac or f in e.ip
                  or any(f in l.lower() for l in e.labels)]
        live.sort(key=lambda e:(0 if now()-e.last<120 else 1,TIER_ORDER[e.tier],-e.rssi))
        return live

    def go(self,key):
        self.page=key; self.frames[key].lift()
        for k,b in self.nav.items():
            b.config(fg=COL["g"] if k==key else COL["dim"], bg=COL["g2"] if k==key else COL["panel"])
        self.redraw()

    def redraw(self):
        if self.page=="sweep": self.radar_static()
        if self.page=="topo": self.redraw_topo()
        self.redraw_tables(); self.redraw_feed(); self.redraw_stats()
        if self.page=="trace": self.redraw_trace()
        if self.page=="asks": self.redraw_asks()
        if self.page=="log": self.redraw_log()

    def redraw_stats(self):
        c=self.store.counts()
        for t in (HIGH,UNK,MED,LOW): self.chips[t].config(text=f"{TIER_MARK[t].strip() or '·'} {t} {c[t]}")
        gw=[e for e in self.store.live() if "GATEWAY" in e.labels or e.ble.get("adapter")]
        self.rail_stats.config(text=f"contacts {len(self.store.ents)}\nnew {self.store.new}\n"
                                    f"dupes {self.store.dupes}\nasks {self.store.nasks} / hops {self.store.hops}\n"
                                    f"gateway {gw[0].ip or gw[0].name if gw else '-'}\n"
                                    f"depth {self.cfg['max_depth']}\n"
                                    f"force {self.cfg['force']}\n"
                                    f"fps {self.cfg.get('fps',120)}")

    def row_vals(self,e):
        return ("NEW" if now()-e.first<60 else (TIER_MARK[e.tier].strip() or "·"), e.name,
                f" {sig_bars(e.rssi)} ", f"{e.rssi:.0f}", e.dist_txt, f"{e.depth}",
                str(e.asks), ", ".join(e.labels[:4]))

    def row_tags(self,e):
        tags=[e.tier]
        if e.closing: tags.append("follow")
        if now()-e.last>120: tags.append("stale")
        if now()-e.first<60: tags.append("new")
        return tuple(tags)

    def fill_tree(self,tree,rows,limit):
        want={e.mac for e in rows[:limit]}
        have=set(tree.get_children())
        for iid in have-want: tree.delete(iid)
        for e in rows[:limit]:
            v=self.row_vals(e); t=self.row_tags(e)
            if e.mac in have: tree.item(e.mac,values=v,tags=t)
            else: tree.insert("","end",iid=e.mac,values=v,tags=t)

    def sync_ent_tree(self):
        f=self.filter.lower()
        if f!=getattr(self,"_ent_filter",""):
            self._ent_filter=f
            self.ent_tree.delete(*self.ent_tree.get_children())
            self.ent_iid.clear()
        with self.store.lock: ents=list(self.store.ents.values())
        def keep(e):
            return (not f) or f in e.name.lower() or f in e.mac or f in e.ip \
                   or any(f in l.lower() for l in e.labels)
        if not self.ent_iid:
            for e in reversed(ents):
                if not keep(e): continue
                self.ent_tree.insert("",0,iid=e.mac,values=self.row_vals(e),tags=self.row_tags(e))
                self.ent_iid[e.mac]=True
            return
        for e in ents:
            if not keep(e) or e.mac in self.ent_iid: continue
            self.ent_tree.insert("",0,iid=e.mac,values=self.row_vals(e),tags=self.row_tags(e))
            self.ent_iid[e.mac]=True
        for iid in list(self.ent_iid):
            e=self.store.ents.get(iid)
            if e: self.ent_tree.item(iid,values=self.row_vals(e),tags=self.row_tags(e))

    def redraw_tables(self):
        if hasattr(self,"fvar"): self.filter=self.fvar.get()
        self.fill_tree(self.near,self.rows(False),12)
        self.sync_ent_tree()

    def redraw_trace(self):
        self.trace_txt.delete("1.0","end")
        e=self.store.ents.get(self.sel) if self.sel else None
        if not e:
            rows=self.rows(); e=rows[0] if rows else None
        if not e: self.trace_txt.insert("end","no target selected"); return
        chain=[]; cur=e; guard=0
        while cur and guard<12: chain.append(cur); cur=self.store.ents.get(cur.parent); guard+=1
        chain.reverse()
        self.trace_txt.insert("end",f"TARGET {e.mac} {e.ip}  {e.name}\n{'-'*52}\n")
        for n in chain:
            self.trace_txt.insert("end",f"hop {n.depth}  {n.mac} {n.ip}  {n.name[:24]}  "
                                        f"asked {n.asks}x  {CONSENT.get(n.consent,n.consent)}\n",n.tier)
        self.trace_txt.insert("end",f"\n{'-'*52}\nunreached / held:\n")
        for n in self.rows():
            if n.depth>=self.cfg["max_depth"]:
                self.trace_txt.insert("end",f"-- {n.mac} {n.ip}  {n.name[:22]}\n",n.tier)

    def redraw_asks(self):
        self.ask_txt.delete("1.0","end")
        self.ask_txt.insert("end",
            "How the press works:\n"
            "  WARDEN borrows a device's MAC and sends a probe request in its name.\n"
            "  Anything that answers is something in THAT device's range, not yours.\n"
            "  Answered devices get promoted one hop deeper and are worked again later.\n"
            "  Depth 1 wired hosts are asked what they expose: 21 ports, forced ARP,\n"
            "  realms, RTSP, SNMP and NetBIOS.\n"
            "  Depth 2 and deeper are asked who they can see: their ARP and IPv6\n"
            "  neighbour caches over SNMP, LLDP/CDP remotes, unicast SSDP,\n"
            "  WS-Discovery, mDNS services and any client table in their admin pages.\n"
            "  Everything they name is promoted a hop deeper under them. Silent\n"
            "  devices keep their press count and come back harder and sooner.\n"
            "  BT peers get l2ping, name demands, SDP, full GATT, RFCOMM and L2CAP\n"
            "  opens, PAN address pulls and a pairing attempt.\n"
            f"  Method: {'SA-spoof + service probe + peer walk + bt press' if getattr(self,'have_inj',False) else 'service probe + peer walk + bt press (sudo for real hops)'}\n"
            f"  Force {self.cfg['force']}/3 · cooldown {self.cfg['ask_cooldown']}s · "
            f"bt re-probe {self.cfg['bt_interval']}s · max depth {self.cfg['max_depth']}\n"
            f"{'-'*64}\n", "ts")
        for t,mac,state,txt in list(self.store.asks)[:200]:
            self.ask_txt.insert("end",time.strftime("%H:%M:%S ",time.localtime(t)),"ts")
            self.ask_txt.insert("end",f"[{state}] ",state)
            self.ask_txt.insert("end",f"{txt}\n")

    def redraw_feed(self):
        ev=list(self.store.events)[:16]
        for i,l in enumerate(self.feed_rows):
            if i<len(ev):
                t,tier,msg=ev[i]
                l.config(text=f"{time.strftime('%H:%M:%S',time.localtime(t))} {TIER_MARK[tier]} {msg}"[:54],
                         fg=TIER_COL[tier])
            else: l.config(text="")

    def redraw_log(self):
        self.log_txt.delete("1.0","end")
        for t,tier,msg in list(self.store.events)[:200]:
            self.log_txt.insert("end",time.strftime("%H:%M:%S ",time.localtime(t)),"ts")
            self.log_txt.insert("end",f"{TIER_MARK[tier]} {msg}\n",tier)
        self.log_txt.see("end")

    def on_select(self,ev=None):
        sel=(ev.widget if ev else self.ent_tree).selection()
        if sel: self.sel=sel[0]; self.show_inspector()

    def pick_blip(self,ev):
        for i in reversed(self.radar.find_overlapping(ev.x-5,ev.y-5,ev.x+5,ev.y+5)):
            for tag in self.radar.gettags(i):
                if tag in self.store.ents: self.sel=tag; self.show_inspector(); return

    def pick_topo(self,ev):
        for i in reversed(self.topo.find_overlapping(ev.x-7,ev.y-7,ev.x+7,ev.y+7)):
            for tag in self.topo.gettags(i):
                if tag in self.store.ents: self.sel=tag; self.show_inspector(); return

    def show_inspector(self):
        e=self.store.ents.get(self.sel)
        if not e: return
        self.i_name.config(text=e.name,fg=TIER_COL[e.tier])
        self.i_tags.config(text=", ".join(e.labels) or "unclassified")
        self.i_tier.config(text=f" {e.tier} · conf {e.conf:.2f} ", bg=TIER_COL[e.tier], fg=COL["bg"])
        v,lab=vendor(e.mac)
        d="wired" if e.src=="eth" else f"{e.dist_txt} ±{unc_of(e.rssi)*100:.0f}%"
        svc=", ".join(str(x) for x in (e.ble.get("sdp") or [])[:4])
        if e.ble.get("net_iface"): svc=(svc+", " if svc else "")+"PAN "+e.ble["net_iface"]
        if e.ble.get("rfcomm"): svc=(svc+", " if svc else "")+"rfcomm "+",".join(map(str,e.ble["rfcomm"]))
        if e.ble.get("peers"): svc=(svc+", " if svc else "")+f"{e.ble['peers']} peer(s) named"
        if e.ble.get("via"): svc=(svc+", " if svc else "")+"named by "+",".join(e.ble["via"][:3])
        if e.ble.get("lldp"): svc=(svc+", " if svc else "")+"lldp "+str(e.ble["lldp"])[:40]
        for k,v2 in dict(mac=e.mac,ip=e.ip or "-",vendor=lab if v else "unknown",
                         model=e.model or "-",rssi=f"{e.rssi:.0f} dBm",distance=d,
                         hop=f"{e.depth} / {self.cfg['max_depth']}",asks=f"{e.asks} asked / {e.replied} replied",
                         consent=CONSENT.get(e.consent,e.consent),
                         first=time.strftime("%H:%M:%S",time.localtime(e.first)),
                         last=time.strftime("%H:%M:%S",time.localtime(e.last)),hits=str(e.hits),
                         trend=f"{e.trend():+.1f} {'^' if e.closing else ''}",
                         svc=svc or "-").items():
            self.i_fields[k].config(text=v2)

    def log(self,tier,msg):
        if msg.startswith(("bt:","ble:")): self.last_bt=now()
        self.store.log(tier,msg)

    def do_mute(self):
        e=self.store.ents.get(self.sel)
        if e: e.muted=True; self.say(f"muted {e.mac}"); self.redraw()

    def do_track(self):
        e=self.store.ents.get(self.sel)
        if e: e.tracked=not e.tracked; self.say(f"track {e.mac}={e.tracked}")

    def set_depth(self):
        try: self.cfg["max_depth"]=clamp(int(self.depth_var.get()),1,6)
        except Exception: pass
        save_cfg(self.cfg); self.redraw_topo()

    def apply_cfg(self):
        try:
            self.cfg["force"]=clamp(int(self.c_force.get()),1,3)
            self.cfg["dwell"]=clamp(int(self.c_dwell.get()),40,2000)
            ch=[int(x) for x in self.c_chans.get().split(",") if x.strip().isdigit()]
            self.cfg["channels"]=ch or CH_ALL
            self.cfg["ask_cooldown"]=clamp(int(self.c_cd.get()),5,180)
            self.cfg["fps"]=clamp(int(self.c_fps.get()),30,240)
            self.cfg["eth_iface"]=self.c_eth.get().strip()
            self.cfg["eth_interval"]=clamp(int(self.c_eint.get()),30,600)
            self.cfg["ble"]=self.c_ble.get().strip()
            self.cfg["bt_interval"]=clamp(int(self.c_bti.get()),15,600)
            self.cfg["fire_high"]=bool(self.c_fire.get())
            save_cfg(self.cfg); self.say("settings applied",COL["green"])
        except Exception as ex: messagebox.showerror("Settings",str(ex),parent=self.root)

    def rebuild(self):
        try: (STATE/"warden-rs").unlink()
        except Exception: pass
        messagebox.showinfo("Sidecar","compiled" if build_sidecar() else "rustc missing or compile failed",parent=self.root)

    def export(self):
        with self.store.lock:
            rows=sorted(list(self.store.ents.values()),key=lambda e:(TIER_ORDER[e.tier],e.first))
        path=filedialog.asksaveasfilename(parent=self.root,defaultextension=".json",
              initialdir=self.cfg.get("export_dir",str(STATE)),initialfile=f"warden-{int(now())}.json",
              filetypes=[("JSON","*.json"),("CSV","*.csv")])
        if not path: return
        keys=("mac","ip","model","ssid","tier","labels","rssi","hits","asks","replied","depth","parent","consent")
        try:
            if path.endswith(".csv"):
                import csv
                with open(path,"w",newline="") as fh:
                    w=csv.writer(fh); w.writerow(list(keys))
                    for e in rows: w.writerow([str(getattr(e,k)).replace(";",",") for k in keys])
            else:
                Path(path).write_text(json.dumps({"warden":VERSION,"counts":self.store.counts(),
                    "entities":[{k:getattr(e,k) for k in keys} for e in rows]},indent=1))
            self.say(f"exported {Path(path).name}",COL["green"])
        except Exception as ex: messagebox.showerror("Export",str(ex),parent=self.root)

    def help_dialog(self):
        messagebox.showinfo("Key map",
            "1-7  pages\nj/k  move\nM mute\nT track\nE export\nD depth\n+/- dwell\n"
            "Space start/stop\nCtrl-R restart\n\nTopology: wheel zoom, drag pan, click select",
            parent=self.root)

    def quit(self):
        self.stop.set(); self.running=False; save_cfg(self.cfg); self.store.save(); self.root.destroy()

def next_sel(app,step):
    rows=app.rows(True)
    if not rows: return None
    macs=[e.mac for e in rows]
    if app.sel not in macs: return macs[0]
    return rows[clamp(macs.index(app.sel)+step,0,len(rows)-1)].mac

def hotkeys(app,ev):
    if isinstance(ev.widget,(tk.Entry,ttk.Combobox,tk.Spinbox,tk.Text)): return
    k=ev.keysym.lower()
    if k in PAGES: app.go(PAGES[k])
    elif k in ("j","down"): app.sel=next_sel(app,1); app.show_inspector()
    elif k in ("k","up"): app.sel=next_sel(app,-1); app.show_inspector()
    elif k=="m": app.do_mute()
    elif k=="t": app.do_track()
    elif k=="e": app.export()
    elif k=="d":
        app.cfg["max_depth"]=app.cfg["max_depth"]%6+1; app.depth_var.set(app.cfg["max_depth"])
        save_cfg(app.cfg); app.redraw_topo()
    elif k in ("plus","equal"): app.cfg["dwell"]=clamp(app.cfg["dwell"]+10,40,2000)
    elif k=="minus": app.cfg["dwell"]=clamp(app.cfg["dwell"]-10,40,2000)
    elif k=="space": app.toggle()
    elif k=="r" and (ev.state & 0x4): app.stop_scan(); app.start()

DEFAULTS={"max_depth":4,"dwell":120,"channels":CH_ALL,"fire_high":True,"fps":120,
          "ignore_random":False,"iface":"","ble":"","eth_iface":"","eth_interval":90,
          "ask_cooldown":15,"mode":"all","export_dir":str(STATE),"bt_interval":45,
          "force":2}
def load_cfg():
    c=dict(DEFAULTS)
    c["max_depth"]=max(3,int(c.get("max_depth",3)))
    if CONF.exists():
        try:
            d=json.loads(CONF.read_text())
            if not d.get("channels"): d["channels"]=CH_ALL
            c.update(d)
        except Exception: pass
    return c
def save_cfg(c):
    try: CONF.write_text(json.dumps(c,indent=1))
    except Exception: pass

_APP=None
def main():
    import argparse
    global _APP
    ap=argparse.ArgumentParser(); ap.add_argument("--demo",action="store_true")
    ap.add_argument("--iface",default=""); ap.add_argument("--fps",type=int,default=0)
    a=ap.parse_args()
    if not (os.environ.get("DISPLAY") or os.environ.get("WAYLAND_DISPLAY")):
        print("no display"); sys.exit(1)
    cfg=load_cfg()
    if a.iface: cfg["iface"]=a.iface
    if a.fps: cfg["fps"]=clamp(a.fps,30,240)
    root=tk.Tk()
    try: root.tk.call("tk","scaling",1.1)
    except Exception: pass
    _APP=App(root,cfg,demo=a.demo)
    root.bind("<Key>",lambda e:hotkeys(_APP,e))
    root.mainloop()

if __name__=="__main__":
    main()
