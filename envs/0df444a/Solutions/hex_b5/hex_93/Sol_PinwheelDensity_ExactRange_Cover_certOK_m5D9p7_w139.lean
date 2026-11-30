-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w139
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:43:02.66528+00:00
-- url     : https://prove2.me/submissions/7ffca3bd-80cb-4d7d-a0de-553d6c58178e

import Definitions.hex_88.hex_84.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w139

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W139 = true := by decide +kernel
