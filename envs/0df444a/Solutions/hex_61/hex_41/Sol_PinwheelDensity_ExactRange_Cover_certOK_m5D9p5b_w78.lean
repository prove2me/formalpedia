-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w78
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.474512+00:00
-- url     : https://prove2.me/submissions/7407ed8a-3838-4805-91cf-4019c3092c40

import Definitions.hex_9d.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w78

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW78 = true := by decide +kernel
