-- Prove2me | solution 2 for SensitivityUnaryGainNumeric.phase0_c_1_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:12.779575+00:00
-- url     : https://prove2.me/submissions/d837a19b-ac26-4e65-96b9-3b2cfb1b1a05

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


/-! Exact unary C(1,7) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 1 7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 1 7) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
