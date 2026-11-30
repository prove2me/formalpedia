-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w83
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:49:30.926157+00:00
-- url     : https://prove2.me/submissions/a7f98496-aac6-4819-8a85-e6fc683dfe0f

import Definitions.hex_fa.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w83

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W83 = true := by decide +kernel
