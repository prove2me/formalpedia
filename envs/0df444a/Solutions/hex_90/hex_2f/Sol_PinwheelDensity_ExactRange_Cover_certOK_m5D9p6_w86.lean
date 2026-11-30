-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:37.487077+00:00
-- url     : https://prove2.me/submissions/d7bb60ad-4578-42c6-b726-0e3a1feaa29a

import Definitions.hex_29.hex_66.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w86

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W86 = true := by decide +kernel
