-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.920138+00:00
-- url     : https://prove2.me/submissions/cb07c7c7-7e97-483f-9f2c-98ab128aa2d6

import Definitions.hex_ce.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W22 = true := by decide +kernel
