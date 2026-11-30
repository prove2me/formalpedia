-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:03.079913+00:00
-- url     : https://prove2.me/submissions/2cfc37ed-92c6-482f-84d1-6de3df83fac5

import Definitions.hex_e7.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W4 = true := by decide +kernel
