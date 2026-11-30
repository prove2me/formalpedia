-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:47.393529+00:00
-- url     : https://prove2.me/submissions/70c145c7-bc62-4d63-b9f6-2338aa2501ab

import Definitions.hex_9f.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W13 = true := by decide +kernel
