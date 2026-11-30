-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:24.337712+00:00
-- url     : https://prove2.me/submissions/c8c39484-38c3-4adc-9989-fa0b25b315a4

import Definitions.hex_0b.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW12 = true := by decide +kernel
