-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:41.238461+00:00
-- url     : https://prove2.me/submissions/e5624e02-b1da-45ba-9ced-ed904e0e8ae0

import Definitions.hex_e6.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW63 = true := by decide +kernel
