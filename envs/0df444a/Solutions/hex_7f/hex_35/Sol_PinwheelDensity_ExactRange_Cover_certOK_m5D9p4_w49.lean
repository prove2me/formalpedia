-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:27:40.476706+00:00
-- url     : https://prove2.me/submissions/7ad3d80f-beaa-4fcc-90d7-b891115293d0

import Definitions.hex_ba.hex_a9.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W49 = true := by decide +kernel
