-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w151
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.749452+00:00
-- url     : https://prove2.me/submissions/0f1a2dca-813e-4e97-abdd-1a94c31218c3

import Definitions.hex_69.hex_89.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w151

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW151 = true := by decide +kernel
