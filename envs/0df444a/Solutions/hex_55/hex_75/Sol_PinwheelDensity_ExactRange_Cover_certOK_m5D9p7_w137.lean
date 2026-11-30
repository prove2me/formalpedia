-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w137
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.489273+00:00
-- url     : https://prove2.me/submissions/63c60f65-f31a-45bd-87c8-f30447b60311

import Definitions.hex_08.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w137

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W137 = true := by decide +kernel
