-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:14.898335+00:00
-- url     : https://prove2.me/submissions/b2cd2535-3008-4d95-9be2-35c79d8e16bc

import Definitions.hex_0f.hex_92.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW37 = true := by decide +kernel
