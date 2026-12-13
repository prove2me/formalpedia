-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w83
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:02.228985+00:00
-- url     : https://prove2.me/submissions/33209dc0-f0d4-4395-8dd6-ff9a53248187

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f2.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w83
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W83 = true := by
  first | rfl | decide
