-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:38.930158+00:00
-- url     : https://prove2.me/submissions/262e42be-d1d0-4364-ae7e-8a5781026ef5

import Definitions.hex_21.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w82

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W82 = true := by decide +kernel
