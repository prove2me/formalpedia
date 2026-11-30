-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:57.645476+00:00
-- url     : https://prove2.me/submissions/fd481b2c-dc0a-423c-b2a9-74cc5b2e3f87

import Definitions.hex_c5.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW29 = true := by decide +kernel
