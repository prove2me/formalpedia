-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.941702+00:00
-- url     : https://prove2.me/submissions/0a865f6f-a821-4360-b8d0-705bb2e209de

import Definitions.hex_c4.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4D9_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W15 = true := by decide +kernel
