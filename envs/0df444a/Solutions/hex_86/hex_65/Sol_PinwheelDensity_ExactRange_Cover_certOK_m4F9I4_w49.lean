-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.005126+00:00
-- url     : https://prove2.me/submissions/6fa272da-7e4b-497f-8343-40c879be986d

import Definitions.hex_37.hex_52.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W49 = true := by decide +kernel
