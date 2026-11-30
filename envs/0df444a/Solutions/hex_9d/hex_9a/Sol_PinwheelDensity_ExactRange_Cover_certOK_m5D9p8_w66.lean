-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.550579+00:00
-- url     : https://prove2.me/submissions/660157ae-2657-4268-a1c2-1a1435a9672e

import Definitions.hex_e0.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W66 = true := by decide +kernel
