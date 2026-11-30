-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:14.840128+00:00
-- url     : https://prove2.me/submissions/b5a24bfc-20e1-404f-97be-eee4ee1bdfda

import Definitions.hex_d5.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW12 = true := by decide +kernel
