-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:37.976391+00:00
-- url     : https://prove2.me/submissions/b76f34b2-236a-4e7d-be35-4191f6beee5c

import Definitions.hex_46.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W14 = true := by decide +kernel
