-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w158
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:25.351516+00:00
-- url     : https://prove2.me/submissions/bdf8932d-09a1-4145-91bc-fadb79b07c9c

import Definitions.hex_09.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w158

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW158 = true := by decide +kernel
