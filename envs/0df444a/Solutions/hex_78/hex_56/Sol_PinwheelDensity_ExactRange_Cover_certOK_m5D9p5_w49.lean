-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:39:15.291242+00:00
-- url     : https://prove2.me/submissions/b900929b-81c2-403e-8af3-9f17d6df0862

import Definitions.hex_e4.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W49 = true := by decide +kernel
