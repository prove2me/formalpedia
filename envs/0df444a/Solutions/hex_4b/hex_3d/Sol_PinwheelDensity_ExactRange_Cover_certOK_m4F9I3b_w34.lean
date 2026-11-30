-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:01.892252+00:00
-- url     : https://prove2.me/submissions/c46c215d-6e25-4989-baad-ffc335658717

import Definitions.hex_e7.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW34 = true := by decide +kernel
