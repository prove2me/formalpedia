-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.257608+00:00
-- url     : https://prove2.me/submissions/aabac372-2c91-410c-828a-a8f3c279b721

import Definitions.hex_94.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW20 = true := by decide +kernel
