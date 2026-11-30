-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w156
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.237443+00:00
-- url     : https://prove2.me/submissions/710dcdfc-3a8b-4728-92bb-106afad293b8

import Definitions.hex_df.hex_69.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w156

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W156 = true := by decide +kernel
