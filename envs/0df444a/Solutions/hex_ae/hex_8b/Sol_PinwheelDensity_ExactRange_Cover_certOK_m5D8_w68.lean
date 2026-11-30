-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w68
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:49.58788+00:00
-- url     : https://prove2.me/submissions/dfcc25b7-80e3-4146-bd11-77a0665d4bb6

import Definitions.hex_03.hex_17.Def_PinwheelDensity_ExactRange_Cert_m5D8_w68

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W68 = true := by decide +kernel
