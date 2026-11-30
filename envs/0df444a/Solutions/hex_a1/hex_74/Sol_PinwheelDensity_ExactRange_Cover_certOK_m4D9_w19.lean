-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:08:56.062717+00:00
-- url     : https://prove2.me/submissions/d4d7548c-8a3c-4249-9461-05bc798711c8

import Definitions.hex_84.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m4D9_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W19 = true := by decide +kernel
