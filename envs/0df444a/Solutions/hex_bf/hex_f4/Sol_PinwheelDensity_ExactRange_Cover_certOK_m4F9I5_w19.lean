-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:38.851532+00:00
-- url     : https://prove2.me/submissions/366805cd-ecd4-48c6-93f2-187321a432dd

import Definitions.hex_63.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W19 = true := by decide +kernel
