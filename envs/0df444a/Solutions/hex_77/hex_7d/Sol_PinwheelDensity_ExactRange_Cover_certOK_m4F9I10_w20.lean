-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:59.043266+00:00
-- url     : https://prove2.me/submissions/964e4dee-68d7-4cc6-9d57-a9fc7bd749df

import Definitions.hex_df.hex_6b.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W20 = true := by decide +kernel
