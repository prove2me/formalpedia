-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.106038+00:00
-- url     : https://prove2.me/submissions/082ae989-f07f-4efa-888f-e661feba3947

import Definitions.hex_78.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W22 = true := by decide +kernel
