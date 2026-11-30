-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w135
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:43.975244+00:00
-- url     : https://prove2.me/submissions/bc1a33ce-3dc4-4e2f-bfb8-0949579e6f7c

import Definitions.hex_bb.hex_bb.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w135

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW135 = true := by decide +kernel
