-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.033068+00:00
-- url     : https://prove2.me/submissions/7c5090ef-fe5c-478b-b353-df1487d9e1de

import Definitions.hex_77.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W54 = true := by decide +kernel
