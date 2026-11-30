-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.552237+00:00
-- url     : https://prove2.me/submissions/208676d0-e342-4dc8-9b8e-f8e370db3616

import Definitions.hex_d1.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w75

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W75 = true := by decide +kernel
