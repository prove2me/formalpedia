-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:07.668304+00:00
-- url     : https://prove2.me/submissions/966d8533-9a0c-4980-a037-bb861ce36ef2

import Definitions.hex_d8.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W66 = true := by decide +kernel
