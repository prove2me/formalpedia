-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:48:34.704995+00:00
-- url     : https://prove2.me/submissions/a71ef9cc-5e65-4f09-8594-09f855a422c6

import Definitions.hex_f0.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D8_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W34 = true := by decide +kernel
