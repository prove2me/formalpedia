-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:35.7574+00:00
-- url     : https://prove2.me/submissions/a5c7d372-5239-40e4-ae58-cbf795fb063e

import Definitions.hex_24.hex_27.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W29 = true := by decide +kernel
