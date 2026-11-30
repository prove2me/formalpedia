-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:28.392146+00:00
-- url     : https://prove2.me/submissions/74280768-ee85-4d84-b723-a469f0fcad67

import Definitions.hex_35.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W12 = true := by decide +kernel
