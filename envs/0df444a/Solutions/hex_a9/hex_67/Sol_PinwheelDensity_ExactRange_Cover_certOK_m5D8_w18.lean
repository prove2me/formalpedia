-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:55.142748+00:00
-- url     : https://prove2.me/submissions/fd756809-c4a2-4817-bb83-251a7afbfc39

import Definitions.hex_4f.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m5D8_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W18 = true := by decide +kernel
