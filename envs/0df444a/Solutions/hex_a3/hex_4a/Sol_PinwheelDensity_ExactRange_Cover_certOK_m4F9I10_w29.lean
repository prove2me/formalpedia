-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:57.048682+00:00
-- url     : https://prove2.me/submissions/c7461efd-e1b3-487c-b2ae-a030471d9498

import Definitions.hex_44.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W29 = true := by decide +kernel
