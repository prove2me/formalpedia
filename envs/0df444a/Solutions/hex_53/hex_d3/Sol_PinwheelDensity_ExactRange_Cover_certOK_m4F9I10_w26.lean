-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:25.601139+00:00
-- url     : https://prove2.me/submissions/6fdb12a4-4eae-4c20-aa28-d854b07f9280

import Definitions.hex_fa.hex_77.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W26 = true := by decide +kernel
