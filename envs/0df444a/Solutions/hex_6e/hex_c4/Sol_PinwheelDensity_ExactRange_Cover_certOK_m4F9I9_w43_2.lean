-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:49.715398+00:00
-- url     : https://prove2.me/submissions/3dc84eda-9df1-4782-8679-d5f630fb1c6e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_47.hex_64.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w43
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W43 = true := by
  first | rfl | decide
