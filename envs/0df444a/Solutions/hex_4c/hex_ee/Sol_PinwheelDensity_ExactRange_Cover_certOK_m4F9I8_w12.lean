-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:19:03.036631+00:00
-- url     : https://prove2.me/submissions/dab39b4e-30b0-4a58-a82e-3f9e5c3eb662

import Definitions.hex_c3.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W12 = true := by decide +kernel
