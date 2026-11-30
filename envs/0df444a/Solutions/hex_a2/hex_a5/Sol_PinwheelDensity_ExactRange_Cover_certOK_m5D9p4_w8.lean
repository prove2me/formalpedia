-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:17.806833+00:00
-- url     : https://prove2.me/submissions/34a7df68-802c-4df5-ba68-f865a18c3990

import Definitions.hex_fd.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W8 = true := by decide +kernel
