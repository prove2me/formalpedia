-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w127
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:46.110551+00:00
-- url     : https://prove2.me/submissions/ef71e8fd-1435-4325-a38f-f4caeec0f32a

import Definitions.hex_0f.hex_c4.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w127

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W127 = true := by decide +kernel
