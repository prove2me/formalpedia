-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:26.577929+00:00
-- url     : https://prove2.me/submissions/d7bd345d-bdfd-4040-a3be-05e26888cfa8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_87.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w23
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W23 = true := by
  first | rfl | decide
