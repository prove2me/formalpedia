-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w196
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.537234+00:00
-- url     : https://prove2.me/submissions/6be02da7-2d7d-440a-837a-e3b79f19f6a3

import Definitions.hex_1d.hex_10.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w196

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W196 = true := by decide +kernel
