-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w59
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.504323+00:00
-- url     : https://prove2.me/submissions/7e2144b0-e697-4b9e-b60f-7ebfd0cc3065

import Definitions.hex_4b.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w59

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W59 = true := by decide +kernel
