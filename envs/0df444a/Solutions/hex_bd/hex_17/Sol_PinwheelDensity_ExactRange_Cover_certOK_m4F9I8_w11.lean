-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:13.290886+00:00
-- url     : https://prove2.me/submissions/ee2591ae-b4e8-4eb4-9209-e6b95dff0d54

import Definitions.hex_d1.hex_92.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W11 = true := by decide +kernel
