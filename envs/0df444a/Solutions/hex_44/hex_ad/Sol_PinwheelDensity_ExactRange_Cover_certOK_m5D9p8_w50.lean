-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.136733+00:00
-- url     : https://prove2.me/submissions/f7930f64-c4c8-43a8-b0e2-54a1ce5948be

import Definitions.hex_7d.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W50 = true := by decide +kernel
