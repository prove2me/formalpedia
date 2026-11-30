-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w126
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:51.079202+00:00
-- url     : https://prove2.me/submissions/4c271705-cd15-46c0-9319-ec188a15b9a6

import Definitions.hex_02.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w126

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W126 = true := by decide +kernel
