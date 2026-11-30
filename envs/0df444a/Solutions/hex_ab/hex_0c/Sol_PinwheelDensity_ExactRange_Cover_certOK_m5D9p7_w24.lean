-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:50.964729+00:00
-- url     : https://prove2.me/submissions/04d5eabe-5eac-4f99-b390-fda51e932dcd

import Definitions.hex_77.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W24 = true := by decide +kernel
