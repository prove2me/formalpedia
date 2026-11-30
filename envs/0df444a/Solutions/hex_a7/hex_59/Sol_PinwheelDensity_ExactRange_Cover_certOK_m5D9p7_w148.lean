-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w148
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.459401+00:00
-- url     : https://prove2.me/submissions/0627d939-5704-4bb6-8528-a8a4ec3215b0

import Definitions.hex_63.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w148

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W148 = true := by decide +kernel
