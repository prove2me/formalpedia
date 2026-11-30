-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:37.963483+00:00
-- url     : https://prove2.me/submissions/3979ad09-b07c-4a29-af86-e98d738413d8

import Definitions.hex_f5.hex_90.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W40 = true := by decide +kernel
