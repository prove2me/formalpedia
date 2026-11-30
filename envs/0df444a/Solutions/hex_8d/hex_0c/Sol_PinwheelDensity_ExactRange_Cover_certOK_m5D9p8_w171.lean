-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w171
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.112139+00:00
-- url     : https://prove2.me/submissions/831a11e3-fbfe-4971-83d3-cfd415e0f6c6

import Definitions.hex_5c.hex_25.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w171

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W171 = true := by decide +kernel
