-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w169
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:48.486247+00:00
-- url     : https://prove2.me/submissions/32a51457-c52f-4e71-84bb-5caf6247570b

import Definitions.hex_86.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w169

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W169 = true := by decide +kernel
