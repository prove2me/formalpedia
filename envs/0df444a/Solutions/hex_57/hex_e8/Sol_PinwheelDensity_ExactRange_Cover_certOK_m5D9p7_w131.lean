-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w131
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:12.260166+00:00
-- url     : https://prove2.me/submissions/ff65fa07-8073-48ed-b472-ec81fdea5d5a

import Definitions.hex_46.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w131

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W131 = true := by decide +kernel
