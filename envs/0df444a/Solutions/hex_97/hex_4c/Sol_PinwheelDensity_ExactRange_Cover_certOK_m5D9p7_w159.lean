-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w159
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:44.268856+00:00
-- url     : https://prove2.me/submissions/74eb4701-2475-4915-9124-02ff82d71deb

import Definitions.hex_db.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w159

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W159 = true := by decide +kernel
