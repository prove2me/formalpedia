-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.123847+00:00
-- url     : https://prove2.me/submissions/8690de84-3d65-4e05-8046-b10eaaf5849d

import Definitions.hex_c1.hex_58.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W45 = true := by decide +kernel
