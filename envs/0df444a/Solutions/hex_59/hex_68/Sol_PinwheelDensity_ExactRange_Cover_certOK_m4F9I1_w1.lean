-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:48:39.042595+00:00
-- url     : https://prove2.me/submissions/9d000574-4bcf-4495-9a6e-92de81b7a83e

import Definitions.hex_b1.hex_88.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I1W1 = true := by decide +kernel
