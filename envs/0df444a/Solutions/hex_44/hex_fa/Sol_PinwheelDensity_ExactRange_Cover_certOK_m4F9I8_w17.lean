-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.263981+00:00
-- url     : https://prove2.me/submissions/fa0879af-ec10-48f0-9077-da62c9410aef

import Definitions.hex_dd.hex_fb.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W17 = true := by decide +kernel
