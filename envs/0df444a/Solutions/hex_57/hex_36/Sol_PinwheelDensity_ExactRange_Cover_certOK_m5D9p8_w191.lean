-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w191
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.601864+00:00
-- url     : https://prove2.me/submissions/38f4319e-545d-4103-a876-3024e6b9dadf

import Definitions.hex_0c.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w191

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W191 = true := by decide +kernel
