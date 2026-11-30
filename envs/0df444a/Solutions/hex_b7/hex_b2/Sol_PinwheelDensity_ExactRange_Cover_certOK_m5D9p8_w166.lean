-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w166
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:52.152782+00:00
-- url     : https://prove2.me/submissions/0063675e-a1d5-4abe-a2c2-5bdb4145e89b

import Definitions.hex_69.hex_11.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w166

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W166 = true := by decide +kernel
