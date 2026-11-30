-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.515185+00:00
-- url     : https://prove2.me/submissions/c0737752-849e-4ba6-a7c7-dca5830c2a17

import Definitions.hex_ac.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W34 = true := by decide +kernel
