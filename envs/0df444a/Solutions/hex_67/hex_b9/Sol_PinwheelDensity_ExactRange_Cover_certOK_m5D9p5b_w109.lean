-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w109
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.992713+00:00
-- url     : https://prove2.me/submissions/ae895531-3ce2-4e9e-920d-d3415fbbcacc

import Definitions.hex_50.hex_25.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w109

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW109 = true := by decide +kernel
