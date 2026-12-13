-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w73
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:25.606598+00:00
-- url     : https://prove2.me/submissions/a60cd95f-bf0d-47a9-bb90-da278adf5cd3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7b.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w73
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W73 = true := by
  first | rfl | decide
