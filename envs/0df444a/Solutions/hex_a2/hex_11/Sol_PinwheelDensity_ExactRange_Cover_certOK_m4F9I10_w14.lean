-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:55.298789+00:00
-- url     : https://prove2.me/submissions/f26bb514-d277-4528-825f-b559c12deb33

import Definitions.hex_78.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W14 = true := by decide +kernel
