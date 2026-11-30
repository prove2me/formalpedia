-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:40.260133+00:00
-- url     : https://prove2.me/submissions/878f9415-a240-4cab-b41b-eca03a798ba7

import Definitions.hex_a1.hex_e4.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W28 = true := by decide +kernel
