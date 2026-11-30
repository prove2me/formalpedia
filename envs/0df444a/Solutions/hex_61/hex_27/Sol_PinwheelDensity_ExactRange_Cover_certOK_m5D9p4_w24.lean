-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:35.734638+00:00
-- url     : https://prove2.me/submissions/96bbf003-ed64-43f5-bd79-d17b71b41123

import Definitions.hex_d6.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W24 = true := by decide +kernel
