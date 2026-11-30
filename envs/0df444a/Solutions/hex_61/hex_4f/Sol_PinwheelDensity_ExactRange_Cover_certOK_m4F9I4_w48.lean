-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.08002+00:00
-- url     : https://prove2.me/submissions/e88ad8e7-5750-475f-987c-8b98e2c7507b

import Definitions.hex_8d.hex_af.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W48 = true := by decide +kernel
