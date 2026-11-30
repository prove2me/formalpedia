-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:38.976944+00:00
-- url     : https://prove2.me/submissions/0356fd11-93f7-4ca4-923f-713dab09d4b4

import Definitions.hex_6a.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W4 = true := by decide +kernel
