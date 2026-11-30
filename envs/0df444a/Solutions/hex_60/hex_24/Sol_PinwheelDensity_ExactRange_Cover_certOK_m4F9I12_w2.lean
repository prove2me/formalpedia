-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:34.186816+00:00
-- url     : https://prove2.me/submissions/f8ac8482-3ff1-4a37-877f-38ad37d3e401

import Definitions.hex_87.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W2 = true := by decide +kernel
