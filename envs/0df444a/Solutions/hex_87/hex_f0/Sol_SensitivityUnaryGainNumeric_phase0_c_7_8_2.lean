-- Prove2me | solution 2 for SensitivityUnaryGainNumeric.phase0_c_7_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:11.37374+00:00
-- url     : https://prove2.me/submissions/6e8d2be7-628e-4987-a245-a687ca4c79e5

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


/-! Exact unary C(7,8) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 7 8
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 7 8) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
