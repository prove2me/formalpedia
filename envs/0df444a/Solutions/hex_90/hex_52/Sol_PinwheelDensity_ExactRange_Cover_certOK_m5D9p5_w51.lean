-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:09.885662+00:00
-- url     : https://prove2.me/submissions/d4fd18e8-cfdc-413b-a9bd-0c1ed4eb8a62

import Definitions.hex_84.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W51 = true := by decide +kernel
