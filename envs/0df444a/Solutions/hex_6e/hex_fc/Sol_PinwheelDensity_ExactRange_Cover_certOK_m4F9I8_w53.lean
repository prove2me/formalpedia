-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.650192+00:00
-- url     : https://prove2.me/submissions/78ece4f0-3dad-4883-b227-5d94e5607ea3

import Definitions.hex_f6.hex_b3.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W53 = true := by decide +kernel
