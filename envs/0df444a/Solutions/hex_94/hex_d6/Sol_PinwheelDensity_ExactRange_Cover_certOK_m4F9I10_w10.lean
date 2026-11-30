-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:46.261343+00:00
-- url     : https://prove2.me/submissions/baf14ece-64ea-46f5-8ded-9651f4c72cd7

import Definitions.hex_f0.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W10 = true := by decide +kernel
