-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:03.369339+00:00
-- url     : https://prove2.me/submissions/b868eeb8-d4a0-4725-95da-ffb4a318a265

import Definitions.hex_51.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W9 = true := by decide +kernel
