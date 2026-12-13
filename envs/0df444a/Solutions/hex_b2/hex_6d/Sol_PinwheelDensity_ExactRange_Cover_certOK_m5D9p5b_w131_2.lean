-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w131
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:12.33932+00:00
-- url     : https://prove2.me/submissions/5b5b578f-5046-423d-9a75-dd296c73584b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d5.hex_52.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w131
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW131 = true := by
  first | rfl | decide
