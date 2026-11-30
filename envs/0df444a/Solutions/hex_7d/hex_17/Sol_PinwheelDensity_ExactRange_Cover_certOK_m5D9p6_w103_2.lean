-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w103
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.545492+00:00
-- url     : https://prove2.me/submissions/980d3f2f-ba2a-4917-aa40-e11731999fc3

import Definitions.hex_f6.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w103

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W103 = true := by decide +kernel
