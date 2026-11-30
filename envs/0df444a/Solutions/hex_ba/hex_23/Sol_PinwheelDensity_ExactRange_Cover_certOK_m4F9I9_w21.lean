-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:25:40.082061+00:00
-- url     : https://prove2.me/submissions/6a4284cf-9f2d-44f7-9311-f0ac8c37d9a3

import Definitions.hex_d7.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W21 = true := by decide +kernel
