-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:25:34.015308+00:00
-- url     : https://prove2.me/submissions/ac37d8f5-d23d-445a-9556-5c5e66d3c430

import Definitions.hex_73.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W33 = true := by decide +kernel
