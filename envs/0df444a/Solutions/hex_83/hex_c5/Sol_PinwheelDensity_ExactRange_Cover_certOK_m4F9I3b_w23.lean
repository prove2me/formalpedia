-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:09.431132+00:00
-- url     : https://prove2.me/submissions/fe616f17-c42d-44f6-8bb1-505345c5276d

import Definitions.hex_e9.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW23 = true := by decide +kernel
