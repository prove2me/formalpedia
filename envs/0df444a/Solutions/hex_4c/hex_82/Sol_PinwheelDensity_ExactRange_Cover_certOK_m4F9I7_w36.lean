-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:06.400461+00:00
-- url     : https://prove2.me/submissions/dbc96de7-bded-4df5-b3d9-20212974cd50

import Definitions.hex_f9.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W36 = true := by decide +kernel
