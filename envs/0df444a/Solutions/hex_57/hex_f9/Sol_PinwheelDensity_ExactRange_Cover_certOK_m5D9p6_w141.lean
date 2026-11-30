-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w141
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.32419+00:00
-- url     : https://prove2.me/submissions/41a5cc80-f7fa-454f-90dc-a8329a1ff13c

import Definitions.hex_e1.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w141

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W141 = true := by decide +kernel
