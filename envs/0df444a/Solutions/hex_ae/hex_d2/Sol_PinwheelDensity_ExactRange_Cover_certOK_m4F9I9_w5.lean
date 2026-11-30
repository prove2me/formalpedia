-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:37.726818+00:00
-- url     : https://prove2.me/submissions/f9a326ce-d399-4f1e-8b95-8a3d648916eb

import Definitions.hex_d6.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W5 = true := by decide +kernel
