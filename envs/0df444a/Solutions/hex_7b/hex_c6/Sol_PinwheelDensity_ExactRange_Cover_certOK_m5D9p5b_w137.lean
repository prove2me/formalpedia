-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w137
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.373773+00:00
-- url     : https://prove2.me/submissions/7cd4ac92-856b-4e1b-a138-92bddfecbbb3

import Definitions.hex_06.hex_55.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w137

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW137 = true := by decide +kernel
