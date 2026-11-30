-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w59
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.953465+00:00
-- url     : https://prove2.me/submissions/5d9c542d-d6bf-4ad4-a9c0-93da83753ba7

import Definitions.hex_61.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w59

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W59 = true := by decide +kernel
