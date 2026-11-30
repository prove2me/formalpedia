-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:17.66034+00:00
-- url     : https://prove2.me/submissions/e6db4241-0989-47cb-b43e-f4a494077d74

import Definitions.hex_90.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW5 = true := by decide +kernel
