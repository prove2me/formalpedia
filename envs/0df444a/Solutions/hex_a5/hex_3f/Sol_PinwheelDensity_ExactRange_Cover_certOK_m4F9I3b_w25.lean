-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:24.481296+00:00
-- url     : https://prove2.me/submissions/bf2e590f-168b-422b-9a77-4b6a46dbc487

import Definitions.hex_2f.hex_6c.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW25 = true := by decide +kernel
