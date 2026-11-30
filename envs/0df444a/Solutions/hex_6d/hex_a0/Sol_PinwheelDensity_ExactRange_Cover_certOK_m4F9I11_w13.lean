-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:44.777462+00:00
-- url     : https://prove2.me/submissions/e531a82f-dca2-44a0-b2d0-fe7c398138bb

import Definitions.hex_42.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W13 = true := by decide +kernel
