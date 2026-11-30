-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:05.993445+00:00
-- url     : https://prove2.me/submissions/c2e17c26-0ad9-4a73-8d2e-758a727b69d4

import Definitions.hex_13.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW22 = true := by decide +kernel
