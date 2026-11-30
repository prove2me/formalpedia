-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.322149+00:00
-- url     : https://prove2.me/submissions/2d42dee5-e776-4636-a273-1e039983509b

import Definitions.hex_a2.hex_5b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w74

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W74 = true := by decide +kernel
