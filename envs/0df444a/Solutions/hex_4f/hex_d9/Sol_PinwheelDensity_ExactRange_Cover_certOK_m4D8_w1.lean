-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:11.476354+00:00
-- url     : https://prove2.me/submissions/e7773163-fd2a-4ae9-a468-5c22f388246c

import Definitions.hex_2e.hex_04.Def_PinwheelDensity_ExactRange_Cert_m4D8_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W1 = true := by decide +kernel
