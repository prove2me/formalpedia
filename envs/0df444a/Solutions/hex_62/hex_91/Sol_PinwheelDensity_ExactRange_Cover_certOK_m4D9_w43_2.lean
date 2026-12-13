-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.707479+00:00
-- url     : https://prove2.me/submissions/f3f8cc3a-9963-4df7-9ff8-de6918bdb4e3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_43.hex_ee.Def_PinwheelDensity_ExactRange_Cert_m4D9_w43
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W43 = true := by
  first | rfl | decide
