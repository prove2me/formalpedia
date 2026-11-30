-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:27:55.304126+00:00
-- url     : https://prove2.me/submissions/91b25f11-8573-4b36-a297-9dd25d3c0491

import Definitions.hex_c2.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4D9_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W14 = true := by decide +kernel
