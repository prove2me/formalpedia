-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.250121+00:00
-- url     : https://prove2.me/submissions/2b73a2dd-980c-4334-8280-31cd9552d029

import Definitions.hex_c8.hex_40.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W20 = true := by decide +kernel
