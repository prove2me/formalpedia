-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:33.783072+00:00
-- url     : https://prove2.me/submissions/eae26e9a-ab6c-4346-a33a-15edf7124fdb

import Definitions.hex_f0.hex_46.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W34 = true := by decide +kernel
