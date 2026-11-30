-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.539878+00:00
-- url     : https://prove2.me/submissions/1c4701cd-59b3-44a7-89ff-9b8b5ea318aa

import Definitions.hex_8c.hex_db.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W54 = true := by decide +kernel
