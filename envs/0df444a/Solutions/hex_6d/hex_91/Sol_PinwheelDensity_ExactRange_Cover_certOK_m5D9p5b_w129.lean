-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w129
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.232843+00:00
-- url     : https://prove2.me/submissions/9c6420b7-2144-4f4d-be40-d90cbddc936d

import Definitions.hex_bb.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w129

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW129 = true := by decide +kernel
