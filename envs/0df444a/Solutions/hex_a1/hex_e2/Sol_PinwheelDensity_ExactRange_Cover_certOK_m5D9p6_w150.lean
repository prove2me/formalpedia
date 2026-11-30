-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w150
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:42.270543+00:00
-- url     : https://prove2.me/submissions/9dca5b07-a895-476b-84b5-8681f845110b

import Definitions.hex_15.hex_b7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w150

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W150 = true := by decide +kernel
