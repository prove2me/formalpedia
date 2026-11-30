-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:09.77054+00:00
-- url     : https://prove2.me/submissions/3b2baf72-6c97-44a9-9b21-7033985d88cd

import Definitions.hex_8b.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW2 = true := by decide +kernel
