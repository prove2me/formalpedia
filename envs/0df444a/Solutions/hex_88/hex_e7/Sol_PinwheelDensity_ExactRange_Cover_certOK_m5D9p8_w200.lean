-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w200
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.131137+00:00
-- url     : https://prove2.me/submissions/26254d52-fe51-470a-9181-12e87881a5fc

import Definitions.hex_a9.hex_d7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w200

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W200 = true := by decide +kernel
