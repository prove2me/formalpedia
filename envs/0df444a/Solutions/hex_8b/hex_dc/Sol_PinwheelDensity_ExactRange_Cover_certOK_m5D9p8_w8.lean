-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:58.062843+00:00
-- url     : https://prove2.me/submissions/9d3dbdd4-8731-48a1-befd-61496137f207

import Definitions.hex_03.hex_05.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W8 = true := by decide +kernel
