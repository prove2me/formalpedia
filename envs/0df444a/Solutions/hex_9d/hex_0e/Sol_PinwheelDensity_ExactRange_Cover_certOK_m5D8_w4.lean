-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:53:55.484219+00:00
-- url     : https://prove2.me/submissions/dee2af6c-1cac-4528-a09b-9d750f2fcefc

import Definitions.hex_cc.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m5D8_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W4 = true := by decide +kernel
