-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:33.888336+00:00
-- url     : https://prove2.me/submissions/e5a2e5e7-333d-44ce-ba43-dbb1915ae191

import Definitions.hex_c5.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W31 = true := by decide +kernel
