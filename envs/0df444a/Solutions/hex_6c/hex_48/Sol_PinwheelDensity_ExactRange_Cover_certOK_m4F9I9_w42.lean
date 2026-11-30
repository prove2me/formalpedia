-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:17.660142+00:00
-- url     : https://prove2.me/submissions/66f2ddb3-7ea5-4fa3-9668-22e281cf794b

import Definitions.hex_c1.hex_9d.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W42 = true := by decide +kernel
