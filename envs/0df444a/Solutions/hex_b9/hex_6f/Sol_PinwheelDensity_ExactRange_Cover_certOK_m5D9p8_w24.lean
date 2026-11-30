-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.786937+00:00
-- url     : https://prove2.me/submissions/6b295368-4ed2-4187-8c8f-61602c0235c5

import Definitions.hex_dd.hex_75.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W24 = true := by decide +kernel
