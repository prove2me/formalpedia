-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w89
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:19.242137+00:00
-- url     : https://prove2.me/submissions/3b6d4d34-8f1f-463e-8b1f-ceff47b26afd

import Definitions.hex_e5.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w89

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W89 = true := by decide +kernel
