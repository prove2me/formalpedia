-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w143
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:13.987392+00:00
-- url     : https://prove2.me/submissions/ef288dfa-9767-4ca6-be3f-fdbdf8abbd71

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8a.hex_e7.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w143
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W143 = true := by
  first | rfl | decide
