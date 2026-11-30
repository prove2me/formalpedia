-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w84
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.338315+00:00
-- url     : https://prove2.me/submissions/e6663d68-6230-4197-919b-bc442f400b2b

import Definitions.hex_09.hex_19.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w84

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW84 = true := by decide +kernel
