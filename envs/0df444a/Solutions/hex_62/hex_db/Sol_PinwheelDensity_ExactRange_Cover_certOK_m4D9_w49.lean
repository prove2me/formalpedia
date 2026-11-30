-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:19:31.443195+00:00
-- url     : https://prove2.me/submissions/a8591ac8-7652-4817-b8ee-a762991b0fc9

import Definitions.hex_29.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m4D9_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W49 = true := by decide +kernel
