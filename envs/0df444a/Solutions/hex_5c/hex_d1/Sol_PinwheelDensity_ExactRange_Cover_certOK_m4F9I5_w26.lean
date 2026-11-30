-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:38.777051+00:00
-- url     : https://prove2.me/submissions/2e772a51-e7c6-462e-b460-b3ada6ac5102

import Definitions.hex_a6.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W26 = true := by decide +kernel
