-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.217232+00:00
-- url     : https://prove2.me/submissions/1f80416b-7788-4809-94b7-46a0f9a1eb07

import Definitions.hex_b3.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W17 = true := by decide +kernel
