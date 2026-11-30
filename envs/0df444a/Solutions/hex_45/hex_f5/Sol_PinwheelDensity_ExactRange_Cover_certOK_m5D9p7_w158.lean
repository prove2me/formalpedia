-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w158
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:46.337588+00:00
-- url     : https://prove2.me/submissions/95c443be-50c4-45dc-a53a-e33f0298e0cc

import Definitions.hex_23.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w158

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W158 = true := by decide +kernel
