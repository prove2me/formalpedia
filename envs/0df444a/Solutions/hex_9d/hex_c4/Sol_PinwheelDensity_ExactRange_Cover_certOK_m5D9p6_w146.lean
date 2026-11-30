-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w146
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:19.259561+00:00
-- url     : https://prove2.me/submissions/4bf4dbc4-6c91-4c89-9b23-5e1d13cd034b

import Definitions.hex_72.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w146

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W146 = true := by decide +kernel
