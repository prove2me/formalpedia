-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:34.989863+00:00
-- url     : https://prove2.me/submissions/1f195fd5-870f-4ab3-8101-a70c95dcd51c

import Definitions.hex_79.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W8 = true := by decide +kernel
