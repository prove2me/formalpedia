-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:05:14.074146+00:00
-- url     : https://prove2.me/submissions/c5bcfb1d-668f-48b5-b94c-c9ef9033b8ef

import Definitions.hex_cd.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m4D9_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W1 = true := by decide +kernel
