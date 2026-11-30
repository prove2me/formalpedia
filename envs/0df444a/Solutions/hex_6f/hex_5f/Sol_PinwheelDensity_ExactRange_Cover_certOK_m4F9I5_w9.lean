-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:50.658298+00:00
-- url     : https://prove2.me/submissions/d8f2b6fb-dca9-4176-a1ba-4990b2793f70

import Definitions.hex_b0.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W9 = true := by decide +kernel
