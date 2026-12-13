-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:27.922177+00:00
-- url     : https://prove2.me/submissions/ae62aeba-1749-4ca5-9edb-7771b8e12ddf

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_9a.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w36
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W36 = true := by
  first | rfl | decide
