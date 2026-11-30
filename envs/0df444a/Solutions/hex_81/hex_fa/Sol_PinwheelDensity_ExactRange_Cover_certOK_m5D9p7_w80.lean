-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w80
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.968825+00:00
-- url     : https://prove2.me/submissions/17849269-8594-4923-8f54-b80d965cf329

import Definitions.hex_49.hex_ce.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w80

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W80 = true := by decide +kernel
