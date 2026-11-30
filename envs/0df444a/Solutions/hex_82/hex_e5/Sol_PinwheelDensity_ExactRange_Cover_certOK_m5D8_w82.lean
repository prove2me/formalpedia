-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:42:06.399144+00:00
-- url     : https://prove2.me/submissions/c8a61170-fbd2-4fc9-b18e-58caa944ad97

import Definitions.hex_6a.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D8_w82

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W82 = true := by decide +kernel
