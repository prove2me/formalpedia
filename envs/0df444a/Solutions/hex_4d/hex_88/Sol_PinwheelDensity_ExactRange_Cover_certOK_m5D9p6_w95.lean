-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w95
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:26:24.039602+00:00
-- url     : https://prove2.me/submissions/d3af4a36-b9c1-444b-b913-61019ee07690

import Definitions.hex_a1.hex_55.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w95

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W95 = true := by decide +kernel
