-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w193
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.844146+00:00
-- url     : https://prove2.me/submissions/77f598d7-c518-400c-b440-9b569629b4a6

import Definitions.hex_ad.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w193

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W193 = true := by decide +kernel
