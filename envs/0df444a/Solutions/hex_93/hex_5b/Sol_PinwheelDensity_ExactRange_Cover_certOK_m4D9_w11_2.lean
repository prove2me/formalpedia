-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.983548+00:00
-- url     : https://prove2.me/submissions/6c08b017-3356-488f-90bb-6a573ac06f1d

import Definitions.hex_83.hex_32.Def_PinwheelDensity_ExactRange_Cert_m4D9_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W11 = true := by decide +kernel
