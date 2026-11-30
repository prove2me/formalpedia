-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:09.791684+00:00
-- url     : https://prove2.me/submissions/48a1c548-6757-48f7-bce3-90ebed0a625b

import Definitions.hex_b3.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4D8_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W12 = true := by decide +kernel
