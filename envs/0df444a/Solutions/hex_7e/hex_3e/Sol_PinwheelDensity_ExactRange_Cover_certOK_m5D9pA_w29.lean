-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:32.908865+00:00
-- url     : https://prove2.me/submissions/73f91558-32ba-406d-a3b4-56db9c3f4c3c

import Definitions.hex_43.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW29 = true := by decide +kernel
