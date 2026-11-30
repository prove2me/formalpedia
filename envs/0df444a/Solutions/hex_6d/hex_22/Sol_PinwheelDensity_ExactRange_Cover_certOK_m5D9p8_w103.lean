-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w103
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.777949+00:00
-- url     : https://prove2.me/submissions/fc2d0449-3188-4ea4-8531-11ece40fb0de

import Definitions.hex_d0.hex_00.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w103

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W103 = true := by decide +kernel
