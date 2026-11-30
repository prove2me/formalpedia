-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w123
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.059254+00:00
-- url     : https://prove2.me/submissions/388b207a-82d3-46b7-b1a7-1c8ead5e9362

import Definitions.hex_79.hex_ea.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w123

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W123 = true := by decide +kernel
