-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.31507+00:00
-- url     : https://prove2.me/submissions/d59876ed-767f-4e08-b0bd-5ac559a7d15e

import Definitions.hex_00.hex_34.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W21 = true := by decide +kernel
