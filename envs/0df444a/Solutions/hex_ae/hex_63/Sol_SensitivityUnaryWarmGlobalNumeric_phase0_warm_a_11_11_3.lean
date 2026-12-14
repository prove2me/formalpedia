-- Prove2me | solution 3 for SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_11_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:58.604704+00:00
-- url     : https://prove2.me/submissions/d9b39bb7-f442-40ce-9b5e-10e28165b3f0

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_a4.hex_c8.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalData
import Definitions.hex_12.hex_d6.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range

namespace SensitivityUnaryWarmGlobalNumeric
end SensitivityUnaryWarmGlobalNumeric


open SensitivityUnaryWarmGlobalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 11 11 prices_11_11
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 11 11) = true := by
  first | rfl | decide
