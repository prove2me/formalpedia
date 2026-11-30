-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:41.792701+00:00
-- url     : https://prove2.me/submissions/e36f67fd-ca32-4396-99c2-b43054188dd0

import Definitions.hex_b8.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W8 = true := by decide +kernel
