-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:10.598645+00:00
-- url     : https://prove2.me/submissions/dbc1e00d-3856-444a-8b8a-c7ac4db3aabf

import Definitions.hex_57.hex_2e.Def_PinwheelDensity_ExactRange_Cert_m4D8_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W38 = true := by decide +kernel
