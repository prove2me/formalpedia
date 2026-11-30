-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w81
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.786514+00:00
-- url     : https://prove2.me/submissions/73e07217-9cd1-4190-a259-9eb714edb652

import Definitions.hex_5d.hex_b9.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w81

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W81 = true := by decide +kernel
