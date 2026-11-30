-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:46:06.575133+00:00
-- url     : https://prove2.me/submissions/9a7f409b-9d0d-4f84-9bce-39117d04146a

import Definitions.hex_ae.hex_a1.Def_PinwheelDensity_ExactRange_Cert_m5D8_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W42 = true := by decide +kernel
