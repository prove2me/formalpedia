-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:17.569075+00:00
-- url     : https://prove2.me/submissions/c812507d-60a2-4977-b50c-0d36f785f9ac

import Definitions.hex_f0.hex_3d.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW27 = true := by decide +kernel
