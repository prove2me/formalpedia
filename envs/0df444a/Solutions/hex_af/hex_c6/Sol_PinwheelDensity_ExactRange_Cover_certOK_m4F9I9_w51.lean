-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.690484+00:00
-- url     : https://prove2.me/submissions/628f6dd7-bd4f-4a6b-88d2-eeb531ba7fb8

import Definitions.hex_1a.hex_4a.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W51 = true := by decide +kernel
