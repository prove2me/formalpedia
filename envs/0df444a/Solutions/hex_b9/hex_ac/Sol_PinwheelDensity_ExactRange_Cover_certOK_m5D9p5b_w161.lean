-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w161
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:24.809011+00:00
-- url     : https://prove2.me/submissions/f3963f66-4edc-4d39-971d-92c2ba684b34

import Definitions.hex_de.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w161

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW161 = true := by decide +kernel
