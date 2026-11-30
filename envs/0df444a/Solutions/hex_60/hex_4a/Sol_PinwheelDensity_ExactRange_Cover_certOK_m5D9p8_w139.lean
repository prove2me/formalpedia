-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w139
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.753453+00:00
-- url     : https://prove2.me/submissions/ebc751b7-4c3c-49a6-b2ea-ba077eddd862

import Definitions.hex_c9.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w139

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W139 = true := by decide +kernel
