-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:42.739338+00:00
-- url     : https://prove2.me/submissions/39866c07-8349-4481-9d8e-77e5a25adcf1

import Definitions.hex_3e.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W12 = true := by decide +kernel
