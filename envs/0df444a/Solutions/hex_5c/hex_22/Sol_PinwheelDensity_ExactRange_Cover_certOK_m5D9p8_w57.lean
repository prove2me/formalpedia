-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w57
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:32:43.196946+00:00
-- url     : https://prove2.me/submissions/09b50702-f95d-4248-b7c4-08c3d051362c

import Definitions.hex_b0.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w57

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W57 = true := by decide +kernel
