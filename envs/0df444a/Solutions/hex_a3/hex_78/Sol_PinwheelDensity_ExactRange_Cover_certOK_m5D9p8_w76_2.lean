-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w76
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:22.035489+00:00
-- url     : https://prove2.me/submissions/4e3f33b1-4d9b-44fd-8a78-db0b3efe1a00

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4a.hex_45.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w76
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W76 = true := by
  first | rfl | decide
