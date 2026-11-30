-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:09:06.737974+00:00
-- url     : https://prove2.me/submissions/570d2bb2-53a7-4470-af13-b219e361464b

import Definitions.hex_c8.hex_53.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW18 = true := by decide +kernel
