-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:25:03.215044+00:00
-- url     : https://prove2.me/submissions/1f251c2d-f216-40cd-8173-70e1c0d17b23

import Definitions.hex_1a.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W17 = true := by decide +kernel
