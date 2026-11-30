-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:05.013587+00:00
-- url     : https://prove2.me/submissions/c3afffa0-69ce-4e7e-94b3-b57509c4fc02

import Definitions.hex_ae.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m4D9_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W55 = true := by decide +kernel
