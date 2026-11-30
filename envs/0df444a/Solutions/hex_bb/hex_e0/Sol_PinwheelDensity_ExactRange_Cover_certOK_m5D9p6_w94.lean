-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w94
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:50.721884+00:00
-- url     : https://prove2.me/submissions/e4cfbbb4-7748-41a3-8c67-d14e855dae36

import Definitions.hex_43.hex_01.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w94

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W94 = true := by decide +kernel
