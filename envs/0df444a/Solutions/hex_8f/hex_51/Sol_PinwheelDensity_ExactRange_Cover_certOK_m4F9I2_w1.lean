-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:20:15.834496+00:00
-- url     : https://prove2.me/submissions/a17fef47-77af-47e8-875e-09c129187dd8

import Definitions.hex_74.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W1 = true := by decide +kernel
