-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w148
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.40474+00:00
-- url     : https://prove2.me/submissions/16a1250b-d820-4995-be30-4f5840648a0b

import Definitions.hex_20.hex_9d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w148

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W148 = true := by decide +kernel
