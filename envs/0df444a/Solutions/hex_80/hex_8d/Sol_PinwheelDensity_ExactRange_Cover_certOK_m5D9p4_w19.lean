-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:41.569973+00:00
-- url     : https://prove2.me/submissions/0bf71fdf-1051-4eee-8e34-850625335103

import Definitions.hex_eb.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W19 = true := by decide +kernel
