-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w205
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.58617+00:00
-- url     : https://prove2.me/submissions/5cb771ac-7155-4409-8694-89951ff62901

import Definitions.hex_1f.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w205

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W205 = true := by decide +kernel
