-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w89
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:06.059093+00:00
-- url     : https://prove2.me/submissions/8556a07f-2081-4dfe-a335-267915df0600

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e5.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w89
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W89 = true := by
  first | rfl | decide
