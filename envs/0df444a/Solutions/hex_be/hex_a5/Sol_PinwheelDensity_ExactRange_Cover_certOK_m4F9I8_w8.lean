-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:19:02.750743+00:00
-- url     : https://prove2.me/submissions/bcef8ee3-159c-4620-af0e-5d941b36e1d0

import Definitions.hex_f9.hex_73.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W8 = true := by decide +kernel
