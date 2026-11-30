-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.piI_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:21:06.254962+00:00
-- url     : https://prove2.me/submissions/592aebc8-f23e-456e-8e61-51a9c55d4892

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_5b.hex_8e.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (a : Fin r) : piI k r (eI k r a) = esI k r a := Fin.ext (by
  rw [piI_val]
  have h1 : ¬ (r ≤ (eI k r a).val ∧ (eI k r a).val ≤ r + k) := by rw [eI_val]; omega
  rw [if_neg h1, eI_val, esI_val])
end PI.UnitaryGroupMassFormula.DLm.NBk
