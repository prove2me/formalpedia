-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w133
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.321148+00:00
-- url     : https://prove2.me/submissions/49822d85-ab96-47e2-8758-5b7d6d5d993a

import Definitions.hex_c2.hex_41.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w133

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W133 = true := by decide +kernel
