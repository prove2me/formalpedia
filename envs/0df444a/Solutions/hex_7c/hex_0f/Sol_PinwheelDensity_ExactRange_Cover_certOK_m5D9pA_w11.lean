-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:09:06.503628+00:00
-- url     : https://prove2.me/submissions/319bf621-54a8-4147-be1d-f270e1053e97

import Definitions.hex_cc.hex_56.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW11 = true := by decide +kernel
