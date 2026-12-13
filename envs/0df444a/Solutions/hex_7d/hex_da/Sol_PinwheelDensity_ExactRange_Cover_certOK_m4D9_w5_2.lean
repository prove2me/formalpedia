-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:13.097566+00:00
-- url     : https://prove2.me/submissions/29444a5a-e498-4900-866c-57162fd9a249

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_3f.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m4D9_w5
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W5 = true := by
  first | rfl | decide
