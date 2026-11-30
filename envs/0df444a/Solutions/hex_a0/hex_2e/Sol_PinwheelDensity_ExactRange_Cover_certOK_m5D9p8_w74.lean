-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:14.751618+00:00
-- url     : https://prove2.me/submissions/37f98dea-6c90-41d9-8db9-8e54def9dc00

import Definitions.hex_1a.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w74

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W74 = true := by decide +kernel
