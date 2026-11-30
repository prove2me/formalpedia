-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w128
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.546531+00:00
-- url     : https://prove2.me/submissions/d0898c6e-2d9e-4d98-9e5a-ac3c4285d3bb

import Definitions.hex_46.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w128

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW128 = true := by decide +kernel
