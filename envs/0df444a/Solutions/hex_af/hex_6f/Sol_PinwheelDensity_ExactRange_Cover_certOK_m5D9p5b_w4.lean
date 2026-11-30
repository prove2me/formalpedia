-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:07.488057+00:00
-- url     : https://prove2.me/submissions/762bfa48-a015-4141-99e4-56c5859c1ece

import Definitions.hex_3d.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW4 = true := by decide +kernel
