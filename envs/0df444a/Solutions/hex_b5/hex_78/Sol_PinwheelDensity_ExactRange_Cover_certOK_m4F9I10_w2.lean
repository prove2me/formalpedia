-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:32.424564+00:00
-- url     : https://prove2.me/submissions/9772dec2-b5d3-4dd5-8365-9d5e1c23a291

import Definitions.hex_dd.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W2 = true := by decide +kernel
