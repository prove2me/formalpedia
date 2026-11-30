-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:32.436642+00:00
-- url     : https://prove2.me/submissions/62329b0a-ca25-4f2d-ac7b-f04336c55f44

import Definitions.hex_e9.hex_60.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW2 = true := by decide +kernel
