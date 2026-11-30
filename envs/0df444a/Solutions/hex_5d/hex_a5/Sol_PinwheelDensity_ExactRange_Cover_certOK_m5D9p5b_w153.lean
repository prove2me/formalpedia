-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w153
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.706056+00:00
-- url     : https://prove2.me/submissions/ed5690d8-21d1-49b4-b3e6-a8131a4b860d

import Definitions.hex_c6.hex_07.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w153

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW153 = true := by decide +kernel
