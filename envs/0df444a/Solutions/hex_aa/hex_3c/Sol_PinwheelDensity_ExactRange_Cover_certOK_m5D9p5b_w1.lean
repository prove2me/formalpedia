-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:42.235202+00:00
-- url     : https://prove2.me/submissions/ae3b605b-0355-4235-b713-d1452896c6a5

import Definitions.hex_79.hex_40.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW1 = true := by decide +kernel
