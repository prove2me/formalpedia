-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:42:07.335415+00:00
-- url     : https://prove2.me/submissions/f38ebc0e-f83c-45f1-b2ca-f9f3763c7353

import Definitions.hex_80.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D8_w86

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W86 = true := by decide +kernel
