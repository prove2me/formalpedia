-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:13.450999+00:00
-- url     : https://prove2.me/submissions/f54bfb07-cbd6-4d61-bbde-d2ea5200c49d

import Definitions.hex_d9.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m4D9_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W16 = true := by decide +kernel
