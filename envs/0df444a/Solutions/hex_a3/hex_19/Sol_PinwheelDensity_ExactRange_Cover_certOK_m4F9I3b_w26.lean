-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:14.404144+00:00
-- url     : https://prove2.me/submissions/f98f4690-c2a6-4d84-ab67-58d8d85dc1ea

import Definitions.hex_76.hex_97.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW26 = true := by decide +kernel
