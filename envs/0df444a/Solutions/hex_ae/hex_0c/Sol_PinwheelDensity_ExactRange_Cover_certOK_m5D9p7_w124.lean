-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w124
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:47.62351+00:00
-- url     : https://prove2.me/submissions/35545dd2-f85e-489a-a708-ed5d59b9fe3d

import Definitions.hex_b4.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w124

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W124 = true := by decide +kernel
