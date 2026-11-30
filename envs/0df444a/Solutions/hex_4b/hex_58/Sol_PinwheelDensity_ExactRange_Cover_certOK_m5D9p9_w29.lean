-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:58:58.923473+00:00
-- url     : https://prove2.me/submissions/6ef0a86a-5fb5-4ede-af60-24896721febc

import Definitions.hex_dd.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W29 = true := by decide +kernel
