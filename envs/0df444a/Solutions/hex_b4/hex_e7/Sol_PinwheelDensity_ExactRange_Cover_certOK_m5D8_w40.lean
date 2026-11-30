-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:09:38.566427+00:00
-- url     : https://prove2.me/submissions/c82d1b62-30fd-43a9-b541-257b550380b0

import Definitions.hex_b0.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m5D8_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W40 = true := by decide +kernel
