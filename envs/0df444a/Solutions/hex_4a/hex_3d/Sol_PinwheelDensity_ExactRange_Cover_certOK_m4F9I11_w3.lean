-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:20.004737+00:00
-- url     : https://prove2.me/submissions/d70899e2-af10-4f89-a9f8-eecb413fc344

import Definitions.hex_37.hex_64.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W3 = true := by decide +kernel
