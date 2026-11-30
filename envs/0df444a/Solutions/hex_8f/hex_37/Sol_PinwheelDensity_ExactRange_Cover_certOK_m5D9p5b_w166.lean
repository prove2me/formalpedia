-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w166
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:53.493232+00:00
-- url     : https://prove2.me/submissions/42fcdfae-c428-4183-911d-7b8abfeb8799

import Definitions.hex_ce.hex_c1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w166

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW166 = true := by decide +kernel
