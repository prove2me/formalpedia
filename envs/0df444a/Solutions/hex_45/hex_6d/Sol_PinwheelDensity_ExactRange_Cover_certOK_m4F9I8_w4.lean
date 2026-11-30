-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:43.492594+00:00
-- url     : https://prove2.me/submissions/fe2aa781-8f45-4a29-a0c4-fd83a7e3f399

import Definitions.hex_57.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W4 = true := by decide +kernel
