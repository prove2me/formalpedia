-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w126
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.231068+00:00
-- url     : https://prove2.me/submissions/fe09e7c5-5324-4e5c-a589-33db6098cef5

import Definitions.hex_9e.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w126

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW126 = true := by decide +kernel
