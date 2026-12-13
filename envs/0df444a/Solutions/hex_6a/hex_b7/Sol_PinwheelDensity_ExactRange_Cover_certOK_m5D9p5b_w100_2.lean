-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:38.158985+00:00
-- url     : https://prove2.me/submissions/898f2abb-38f8-4ad4-9e89-a5b68297b66c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_af.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w100
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW100 = true := by
  first | rfl | decide
