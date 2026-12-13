-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:50.520367+00:00
-- url     : https://prove2.me/submissions/e4e0e855-4d2a-436f-8734-c7c98aac28a4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4c.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w26
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W26 = true := by
  first | rfl | decide
