-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:14.420668+00:00
-- url     : https://prove2.me/submissions/4a0419ca-a755-45e7-8047-7e579aaebecb

import Definitions.hex_5f.hex_27.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W24 = true := by decide +kernel
