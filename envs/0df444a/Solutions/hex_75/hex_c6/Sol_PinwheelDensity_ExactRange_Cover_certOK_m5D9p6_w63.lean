-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:43.566751+00:00
-- url     : https://prove2.me/submissions/6e1ce946-118e-4f9d-8c8a-f37af2e1b64b

import Definitions.hex_49.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W63 = true := by decide +kernel
