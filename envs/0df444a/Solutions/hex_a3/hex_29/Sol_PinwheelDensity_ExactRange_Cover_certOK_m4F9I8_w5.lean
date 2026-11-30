-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:06:14.883397+00:00
-- url     : https://prove2.me/submissions/adf630b1-7a30-4bcc-a5f5-064a1bfd6217

import Definitions.hex_16.hex_df.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W5 = true := by decide +kernel
