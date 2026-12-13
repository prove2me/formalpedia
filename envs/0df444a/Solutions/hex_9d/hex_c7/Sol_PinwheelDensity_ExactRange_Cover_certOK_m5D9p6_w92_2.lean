-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w92
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:06.59601+00:00
-- url     : https://prove2.me/submissions/47eda46e-7152-40ff-84d8-0c7a76cde216

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cd.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w92
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W92 = true := by
  first | rfl | decide
