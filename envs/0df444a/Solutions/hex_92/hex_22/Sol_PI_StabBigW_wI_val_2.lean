-- Prove2me | solution 2 for PI.StabBigW.wI_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:54.703234+00:00
-- url     : https://prove2.me/submissions/58147a4d-82c9-4461-9b6e-a209965ef251

import Definitions.hex_19.hex_d3.Def_Formalism_PeriodIntegrals_StabBig
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_64.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LargeStabilizerInverse_GLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.StabBigW
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
theorem solution (t : Fin (k + 1)) : (wI k r t).val = r + t.val := by 
  rfl
