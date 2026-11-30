-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w141
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.619613+00:00
-- url     : https://prove2.me/submissions/51d8f3e1-c4cc-41a6-95c0-780cf7f50e57

import Definitions.hex_ea.hex_11.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w141

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W141 = true := by decide +kernel
