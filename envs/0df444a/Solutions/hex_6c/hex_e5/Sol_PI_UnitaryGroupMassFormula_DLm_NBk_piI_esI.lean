-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.piI_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:21:57.604345+00:00
-- url     : https://prove2.me/submissions/386fdd9d-688b-4748-9568-d15405da37a1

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
theorem _root_.solution (a : Fin r) : piI k r (esI k r a) = eI k r a := Fin.ext (by
  rw [piI_val]
  have h1 : ¬ (r ≤ (esI k r a).val ∧ (esI k r a).val ≤ r + k) := by rw [esI_val]; omega
  rw [if_neg h1, esI_val, eI_val]
  omega)
end PI.UnitaryGroupMassFormula.DLm.NBk
