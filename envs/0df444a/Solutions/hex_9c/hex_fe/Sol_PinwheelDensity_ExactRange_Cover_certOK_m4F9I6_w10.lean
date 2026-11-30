-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.933252+00:00
-- url     : https://prove2.me/submissions/44ebaca7-2370-4441-9cde-9f2ac200d1ba

import Definitions.hex_9e.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W10 = true := by decide +kernel
