-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:32.030646+00:00
-- url     : https://prove2.me/submissions/3c44d611-bb4f-4caa-b1f4-760dcdb44de6

import Definitions.hex_30.hex_26.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W16 = true := by decide +kernel
