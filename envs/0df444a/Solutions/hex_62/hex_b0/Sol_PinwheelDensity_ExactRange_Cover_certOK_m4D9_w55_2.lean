-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:10.614224+00:00
-- url     : https://prove2.me/submissions/50fa0064-1782-4eb3-b869-2b831d2bccd5

import Definitions.hex_ae.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m4D9_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W55 = true := by decide +kernel
