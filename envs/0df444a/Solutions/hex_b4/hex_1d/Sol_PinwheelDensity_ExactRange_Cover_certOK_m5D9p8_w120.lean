-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w120
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.84464+00:00
-- url     : https://prove2.me/submissions/7dc0b821-9b84-488e-881a-6b38bb6c39f6

import Definitions.hex_56.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w120

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W120 = true := by decide +kernel
