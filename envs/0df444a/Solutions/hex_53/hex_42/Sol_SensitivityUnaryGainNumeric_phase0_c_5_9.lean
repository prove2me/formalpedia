-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.phase0_c_5_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:16:16.043204+00:00
-- url     : https://prove2.me/submissions/042a7436-c202-4773-9e61-439ef0366731

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_75.hex_9f.Def_Sensitivity214439_Phase0_Solutions_UnaryGainFast
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


/-! Exact unary C(5,9) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 5 9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 5 9) = true  := by
  decide +kernel


