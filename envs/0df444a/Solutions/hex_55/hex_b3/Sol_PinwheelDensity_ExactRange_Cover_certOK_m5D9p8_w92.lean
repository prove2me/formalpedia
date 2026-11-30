-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w92
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.177359+00:00
-- url     : https://prove2.me/submissions/21813d15-83db-49d6-b359-cedf01d84fee

import Definitions.hex_80.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w92

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W92 = true := by decide +kernel
