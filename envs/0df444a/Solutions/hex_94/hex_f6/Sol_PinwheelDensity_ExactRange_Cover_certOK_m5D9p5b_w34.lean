-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.368941+00:00
-- url     : https://prove2.me/submissions/5a70971e-3e1b-46da-948a-7fffde4e8f81

import Definitions.hex_0f.hex_5e.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW34 = true := by decide +kernel
