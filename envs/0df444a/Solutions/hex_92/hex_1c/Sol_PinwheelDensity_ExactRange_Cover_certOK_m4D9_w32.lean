-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:23.97349+00:00
-- url     : https://prove2.me/submissions/83bb347e-89eb-4daf-a8ba-d230207f8d47

import Definitions.hex_dd.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m4D9_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W32 = true := by decide +kernel
