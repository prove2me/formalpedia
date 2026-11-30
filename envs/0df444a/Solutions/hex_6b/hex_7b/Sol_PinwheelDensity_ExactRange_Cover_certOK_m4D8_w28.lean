-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:11.356491+00:00
-- url     : https://prove2.me/submissions/f8418fab-5987-4a03-8dd4-9dbc320d153f

import Definitions.hex_60.hex_85.Def_PinwheelDensity_ExactRange_Cert_m4D8_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W28 = true := by decide +kernel
