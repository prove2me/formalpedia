-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:07.735402+00:00
-- url     : https://prove2.me/submissions/a2428712-d387-49ba-995a-9c555025a08f

import Definitions.hex_70.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W63 = true := by decide +kernel
