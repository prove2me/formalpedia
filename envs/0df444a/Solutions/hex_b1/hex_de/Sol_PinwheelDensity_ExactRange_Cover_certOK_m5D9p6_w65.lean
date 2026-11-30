-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.554117+00:00
-- url     : https://prove2.me/submissions/e3ee9316-6930-4a41-ad23-1ec96b3a2d75

import Definitions.hex_08.hex_37.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W65 = true := by decide +kernel
