-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:15.003791+00:00
-- url     : https://prove2.me/submissions/d2f6afe5-dee4-41ae-89f6-505f3bf9386a

import Definitions.hex_be.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w82

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W82 = true := by decide +kernel
