-- Prove2me | solution 2 for SensitivityUnaryGainNumeric.phase0_c_10_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:46.042166+00:00
-- url     : https://prove2.me/submissions/025cfcd4-000a-4890-8544-1acd8e9a0030

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_75.hex_9f.Def_Sensitivity214439_Phase0_Solutions_UnaryGainFast
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


/-! Exact unary C(10,10) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 10 10
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 10 10) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
