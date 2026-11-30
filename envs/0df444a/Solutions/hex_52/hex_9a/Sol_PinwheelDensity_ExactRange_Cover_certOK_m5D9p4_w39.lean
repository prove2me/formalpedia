-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:11:57.027772+00:00
-- url     : https://prove2.me/submissions/9c56c236-5837-479f-beae-3842e0957b5b

import Definitions.hex_3d.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W39 = true := by decide +kernel
