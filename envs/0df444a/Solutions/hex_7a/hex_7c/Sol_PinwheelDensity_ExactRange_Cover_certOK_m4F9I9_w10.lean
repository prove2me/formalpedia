-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:07:50.832156+00:00
-- url     : https://prove2.me/submissions/7793df54-d363-42ff-b44e-1553d0637978

import Definitions.hex_ad.hex_47.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W10 = true := by decide +kernel
