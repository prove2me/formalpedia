-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w136
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:39.3859+00:00
-- url     : https://prove2.me/submissions/120f3fb4-e163-40e6-a514-67c041f2baca

import Definitions.hex_20.hex_46.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w136

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W136 = true := by decide +kernel
