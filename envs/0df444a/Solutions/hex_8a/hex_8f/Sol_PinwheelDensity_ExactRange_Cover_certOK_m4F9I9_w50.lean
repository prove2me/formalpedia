-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.70697+00:00
-- url     : https://prove2.me/submissions/a045ee8a-81af-4f16-b236-e16e22c68322

import Definitions.hex_7f.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W50 = true := by decide +kernel
