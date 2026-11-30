-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:14.823446+00:00
-- url     : https://prove2.me/submissions/d653d221-08e6-477a-b603-24aaaaec2701

import Definitions.hex_28.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW13 = true := by decide +kernel
