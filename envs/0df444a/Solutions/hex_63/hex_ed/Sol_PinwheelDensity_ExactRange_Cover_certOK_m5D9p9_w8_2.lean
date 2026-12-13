-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:42.199482+00:00
-- url     : https://prove2.me/submissions/9914e356-f308-4226-a2ff-7c6e307c6689

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c2.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w8
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W8 = true := by
  first | rfl | decide
