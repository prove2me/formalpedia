-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.332292+00:00
-- url     : https://prove2.me/submissions/bc6989f3-7751-486c-aaf5-b425ff8fed0d

import Definitions.hex_d0.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W25 = true := by decide +kernel
