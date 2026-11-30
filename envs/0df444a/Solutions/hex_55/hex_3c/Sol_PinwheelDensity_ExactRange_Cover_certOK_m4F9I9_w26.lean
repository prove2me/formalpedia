-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:32.096256+00:00
-- url     : https://prove2.me/submissions/4fa1de24-bb6b-48c0-a087-69ca9dbb74ff

import Definitions.hex_4c.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W26 = true := by decide +kernel
