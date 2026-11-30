-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.998586+00:00
-- url     : https://prove2.me/submissions/9c478107-5228-4890-8d97-cf45eb6fa76c

import Definitions.hex_74.hex_a1.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW33 = true := by decide +kernel
