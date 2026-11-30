-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:56.578899+00:00
-- url     : https://prove2.me/submissions/abefc20e-17e6-407e-a662-34261dd1356b

import Definitions.hex_a8.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW47 = true := by decide +kernel
