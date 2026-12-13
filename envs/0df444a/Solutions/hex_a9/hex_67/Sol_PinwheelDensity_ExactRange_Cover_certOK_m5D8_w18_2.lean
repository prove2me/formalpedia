-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:20.607431+00:00
-- url     : https://prove2.me/submissions/d430253b-7536-4c9b-88e7-29c7753f9a89

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4f.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m5D8_w18
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W18 = true := by
  first | rfl | decide
