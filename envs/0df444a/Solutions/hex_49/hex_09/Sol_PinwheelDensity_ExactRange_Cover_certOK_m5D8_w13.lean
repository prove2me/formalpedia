-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:54.033132+00:00
-- url     : https://prove2.me/submissions/12971927-4f48-4838-8573-50b4c73323ea

import Definitions.hex_c2.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D8_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W13 = true := by decide +kernel
