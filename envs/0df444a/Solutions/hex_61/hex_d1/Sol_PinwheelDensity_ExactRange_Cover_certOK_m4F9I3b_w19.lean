-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:12:00.159233+00:00
-- url     : https://prove2.me/submissions/8ae7f900-540e-4108-88dd-846a3c065d59

import Definitions.hex_c9.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW19 = true := by decide +kernel
