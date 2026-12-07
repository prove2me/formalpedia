-- Prove2me | solution 2 for SensitivityUnaryGainNumeric.phase0_c_8_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:11.339518+00:00
-- url     : https://prove2.me/submissions/9cea1678-39c6-465e-90c3-b57c7c6d4dc6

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


/-! Exact unary C(8,9) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 8 9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 8 9) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
