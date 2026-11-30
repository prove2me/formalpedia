-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w107
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:59.030933+00:00
-- url     : https://prove2.me/submissions/70cb7498-32f4-4ae7-bee5-b398b8d7b286

import Definitions.hex_47.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w107

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W107 = true := by decide +kernel
