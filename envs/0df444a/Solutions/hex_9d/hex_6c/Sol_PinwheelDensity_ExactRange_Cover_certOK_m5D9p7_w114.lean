-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w114
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.474634+00:00
-- url     : https://prove2.me/submissions/39bc06ce-ff3b-4c34-a245-7163cf44b1c2

import Definitions.hex_28.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w114

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W114 = true := by decide +kernel
