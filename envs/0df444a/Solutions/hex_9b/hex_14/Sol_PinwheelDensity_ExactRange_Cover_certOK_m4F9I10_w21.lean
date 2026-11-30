-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:21.442049+00:00
-- url     : https://prove2.me/submissions/9065f84b-364d-4527-be9c-d2d69b5740e0

import Definitions.hex_b5.hex_77.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W21 = true := by decide +kernel
