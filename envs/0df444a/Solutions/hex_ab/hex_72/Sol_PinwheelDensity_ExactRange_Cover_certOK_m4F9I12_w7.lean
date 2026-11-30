-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:27.819287+00:00
-- url     : https://prove2.me/submissions/aa07d870-e46d-4053-b5eb-1a92ada325df

import Definitions.hex_26.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W7 = true := by decide +kernel
