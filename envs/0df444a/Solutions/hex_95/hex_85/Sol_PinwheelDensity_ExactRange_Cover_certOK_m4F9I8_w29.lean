-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:43.753192+00:00
-- url     : https://prove2.me/submissions/9edc8a2d-2d0c-41f0-baac-2c8194312ac9

import Definitions.hex_ea.hex_76.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W29 = true := by decide +kernel
