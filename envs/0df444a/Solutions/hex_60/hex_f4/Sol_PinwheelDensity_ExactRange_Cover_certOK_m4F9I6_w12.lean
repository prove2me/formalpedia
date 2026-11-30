-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:39.147014+00:00
-- url     : https://prove2.me/submissions/83f12ace-8e0e-440f-b0a8-4312a5594084

import Definitions.hex_c3.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W12 = true := by decide +kernel
