-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:30:34.800931+00:00
-- url     : https://prove2.me/submissions/f4526e78-ffb3-4206-a5c5-d45c7ec35802

import Definitions.hex_e0.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I1W3 = true := by decide +kernel
