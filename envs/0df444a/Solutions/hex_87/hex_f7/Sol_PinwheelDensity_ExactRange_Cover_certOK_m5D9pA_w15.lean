-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:31:01.209577+00:00
-- url     : https://prove2.me/submissions/e7b72ab8-a1f2-4158-9b42-207be4862e32

import Definitions.hex_ea.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW15 = true := by decide +kernel
