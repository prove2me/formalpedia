-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:01.528158+00:00
-- url     : https://prove2.me/submissions/3165d553-cb92-488c-b43c-f0dda8bf640a

import Definitions.hex_89.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W30 = true := by decide +kernel
