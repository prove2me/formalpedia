-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w59
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.779806+00:00
-- url     : https://prove2.me/submissions/121a2bfa-b5c7-46f3-9942-472bddc6cc44

import Definitions.hex_a4.hex_b9.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w59

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W59 = true := by decide +kernel
