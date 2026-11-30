-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w210
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.756427+00:00
-- url     : https://prove2.me/submissions/e06aefe0-b585-4f27-9643-b46f0965b6a0

import Definitions.hex_29.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w210

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W210 = true := by decide +kernel
