-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:22.815315+00:00
-- url     : https://prove2.me/submissions/7b56c467-4553-432c-a9b4-fae518a9b2e9

import Definitions.hex_a0.hex_23.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W29 = true := by decide +kernel
