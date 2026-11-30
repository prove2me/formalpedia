-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.270488+00:00
-- url     : https://prove2.me/submissions/67336299-fdb7-47d6-9956-26ad135bb87b

import Definitions.hex_c8.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW2 = true := by decide +kernel
