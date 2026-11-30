-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:18.006273+00:00
-- url     : https://prove2.me/submissions/8f26450d-f665-4af7-bf02-1b4a3c951b02

import Definitions.hex_a5.hex_16.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W6 = true := by decide +kernel
