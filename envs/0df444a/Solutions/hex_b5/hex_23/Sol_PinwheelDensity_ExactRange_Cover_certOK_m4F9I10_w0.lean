-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:25.018129+00:00
-- url     : https://prove2.me/submissions/5a8befcd-de9a-473d-8dc0-9c4c660d6ac7

import Definitions.hex_ce.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W0 = true := by decide +kernel
