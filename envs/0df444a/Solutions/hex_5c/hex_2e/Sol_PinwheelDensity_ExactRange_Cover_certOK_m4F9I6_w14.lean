-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:25.819122+00:00
-- url     : https://prove2.me/submissions/9572722f-021c-4daa-985b-d40825aa69a7

import Definitions.hex_b7.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W14 = true := by decide +kernel
