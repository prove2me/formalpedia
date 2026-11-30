-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w92
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:12:01.030578+00:00
-- url     : https://prove2.me/submissions/d3c441df-badf-4f40-a2eb-8c50f1763026

import Definitions.hex_cd.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w92

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W92 = true := by decide +kernel
