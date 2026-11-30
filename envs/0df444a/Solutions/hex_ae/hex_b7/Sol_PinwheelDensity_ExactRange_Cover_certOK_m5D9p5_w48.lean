-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:46.060421+00:00
-- url     : https://prove2.me/submissions/76d872b9-1f41-42ca-a145-d22b2489a6cd

import Definitions.hex_36.hex_ea.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W48 = true := by decide +kernel
