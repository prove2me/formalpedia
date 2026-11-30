-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:48.203526+00:00
-- url     : https://prove2.me/submissions/8fcf9794-3fef-44c1-97ca-74c7362fc088

import Definitions.hex_9d.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW20 = true := by decide +kernel
