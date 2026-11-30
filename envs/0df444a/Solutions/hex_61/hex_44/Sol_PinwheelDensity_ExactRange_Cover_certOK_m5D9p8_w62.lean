-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.16821+00:00
-- url     : https://prove2.me/submissions/4c0a5cc2-a8de-44c0-aab8-765a428c220e

import Definitions.hex_f6.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W62 = true := by decide +kernel
