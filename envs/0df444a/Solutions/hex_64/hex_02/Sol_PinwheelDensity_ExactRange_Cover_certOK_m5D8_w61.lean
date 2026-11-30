-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:28.571959+00:00
-- url     : https://prove2.me/submissions/768d5d23-4225-41ab-af2e-8bc5eac5f0db

import Definitions.hex_65.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D8_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W61 = true := by decide +kernel
