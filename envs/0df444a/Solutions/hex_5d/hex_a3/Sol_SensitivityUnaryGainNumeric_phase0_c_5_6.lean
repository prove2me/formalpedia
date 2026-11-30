-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.phase0_c_5_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:15:48.012649+00:00
-- url     : https://prove2.me/submissions/80b3eda1-239a-430a-87a2-bfdd29fcff8b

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


open SensitivityUnaryGainNumeric


theorem _root_.solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 5 6
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 5 6) = true  := by
  decide +kernel


