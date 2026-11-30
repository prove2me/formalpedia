-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:34.740711+00:00
-- url     : https://prove2.me/submissions/a6ac6559-cbb0-49ee-82f7-8f621c5f8026

import Definitions.hex_11.hex_99.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W9 = true := by decide +kernel
