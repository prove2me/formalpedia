-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.907251+00:00
-- url     : https://prove2.me/submissions/6473fa8e-9de3-4dec-9c12-3df17c1c545a

import Definitions.hex_d3.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W40 = true := by decide +kernel
