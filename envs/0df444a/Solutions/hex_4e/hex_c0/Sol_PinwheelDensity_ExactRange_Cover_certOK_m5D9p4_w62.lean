-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:55:20.967695+00:00
-- url     : https://prove2.me/submissions/dada1fad-dbff-4151-ba38-1bcdccb33ba7

import Definitions.hex_d1.hex_37.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W62 = true := by decide +kernel
