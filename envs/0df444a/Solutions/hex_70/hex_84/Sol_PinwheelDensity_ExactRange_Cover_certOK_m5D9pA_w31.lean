-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:06.590637+00:00
-- url     : https://prove2.me/submissions/d57f5c80-8286-4d97-a477-85e4906713d2

import Definitions.hex_33.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW31 = true := by decide +kernel
