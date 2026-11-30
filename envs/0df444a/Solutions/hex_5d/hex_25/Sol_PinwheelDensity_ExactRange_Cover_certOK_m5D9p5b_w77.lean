-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w77
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:43.833235+00:00
-- url     : https://prove2.me/submissions/24c13684-dc7a-4091-bfea-a5b54cde5508

import Definitions.hex_c3.hex_6c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w77

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW77 = true := by decide +kernel
