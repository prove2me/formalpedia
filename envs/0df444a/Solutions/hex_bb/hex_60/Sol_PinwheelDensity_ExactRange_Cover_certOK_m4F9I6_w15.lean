-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.587744+00:00
-- url     : https://prove2.me/submissions/cd2ee84e-543a-4718-8064-047e1331501d

import Definitions.hex_9a.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W15 = true := by decide +kernel
