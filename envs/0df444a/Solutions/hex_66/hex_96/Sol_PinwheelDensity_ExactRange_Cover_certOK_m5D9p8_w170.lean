-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w170
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:28.273146+00:00
-- url     : https://prove2.me/submissions/d38c79e4-bec1-4b1d-8d0f-9bba5cf55141

import Definitions.hex_8f.hex_13.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w170

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W170 = true := by decide +kernel
