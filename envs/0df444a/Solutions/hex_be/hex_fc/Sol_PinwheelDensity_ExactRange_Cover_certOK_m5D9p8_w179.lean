-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w179
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.599985+00:00
-- url     : https://prove2.me/submissions/bb5c98e5-963a-42e7-9c1f-e80a5814eab3

import Definitions.hex_b2.hex_21.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w179

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W179 = true := by decide +kernel
