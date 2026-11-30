-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w64
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.614309+00:00
-- url     : https://prove2.me/submissions/f7e4b495-6997-42b2-933d-bdb4e4aeff60

import Definitions.hex_98.hex_af.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W64 = true := by decide +kernel
