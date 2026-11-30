-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.097137+00:00
-- url     : https://prove2.me/submissions/f3268092-ac3b-4b60-b9b3-93f13b7565ac

import Definitions.hex_f7.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W16 = true := by decide +kernel
