-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:27:55.089187+00:00
-- url     : https://prove2.me/submissions/b2d9aaca-c49c-4000-8d69-90a5dea46e38

import Definitions.hex_d7.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W21 = true := by decide +kernel
