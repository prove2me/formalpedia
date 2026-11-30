-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w161
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:49.993796+00:00
-- url     : https://prove2.me/submissions/35013068-e880-42c9-886a-f03930d61bee

import Definitions.hex_b9.hex_24.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w161

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W161 = true := by decide +kernel
