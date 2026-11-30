-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:21:40.855487+00:00
-- url     : https://prove2.me/submissions/6e9776eb-f037-402b-92d8-6200ac3fff37

import Definitions.hex_70.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W1 = true := by decide +kernel
