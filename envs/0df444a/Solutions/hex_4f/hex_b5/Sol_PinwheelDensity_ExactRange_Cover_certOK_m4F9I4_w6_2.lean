-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:37.303769+00:00
-- url     : https://prove2.me/submissions/dfbda0b4-22a3-454a-a7cb-d60711693fe7

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ee.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w6
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W6 = true := by
  first | rfl | decide
