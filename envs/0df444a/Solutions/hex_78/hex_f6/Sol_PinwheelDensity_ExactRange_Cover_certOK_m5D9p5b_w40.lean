-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:37.363177+00:00
-- url     : https://prove2.me/submissions/b9520302-e578-4954-addc-d5ff53b053e2

import Definitions.hex_20.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW40 = true := by decide +kernel
