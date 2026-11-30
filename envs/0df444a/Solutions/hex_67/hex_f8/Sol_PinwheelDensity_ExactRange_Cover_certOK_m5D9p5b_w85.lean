-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w85
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.335915+00:00
-- url     : https://prove2.me/submissions/517fb24e-c95a-4315-941d-7c919840162d

import Definitions.hex_09.hex_26.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w85

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW85 = true := by decide +kernel
