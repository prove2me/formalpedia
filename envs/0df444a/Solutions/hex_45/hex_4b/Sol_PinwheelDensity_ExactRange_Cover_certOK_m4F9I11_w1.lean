-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:25.659008+00:00
-- url     : https://prove2.me/submissions/235cca63-0d54-41be-8c4e-0c447cc5fe37

import Definitions.hex_c6.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W1 = true := by decide +kernel
