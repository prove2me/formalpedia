-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:02.545592+00:00
-- url     : https://prove2.me/submissions/7d31297b-b287-49c0-af07-d1fa5ee1bb41

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_fd.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w43
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W43 = true := by
  first | rfl | decide
