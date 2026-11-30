-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:48.209429+00:00
-- url     : https://prove2.me/submissions/0a8a8bc9-e5aa-48a1-9443-914e7aae31e6

import Definitions.hex_b3.hex_59.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW16 = true := by decide +kernel
