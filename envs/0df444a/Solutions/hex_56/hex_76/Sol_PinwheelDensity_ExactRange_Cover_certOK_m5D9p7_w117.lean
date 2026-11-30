-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w117
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.422207+00:00
-- url     : https://prove2.me/submissions/26234b14-39c3-4c6f-a603-e7742819c911

import Definitions.hex_76.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w117

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W117 = true := by decide +kernel
