-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:13.153292+00:00
-- url     : https://prove2.me/submissions/80c26ab5-4343-4376-9acd-42b890a6c8e4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_13.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w150
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W150 = true := by
  first | rfl | decide
