-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w192
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.875403+00:00
-- url     : https://prove2.me/submissions/380f3b70-fbda-416e-a10d-fc7b0b4c1db0

import Definitions.hex_32.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w192

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W192 = true := by decide +kernel
