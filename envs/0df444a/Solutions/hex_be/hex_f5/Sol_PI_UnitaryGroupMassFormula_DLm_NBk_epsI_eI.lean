-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.epsI_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:05.517123+00:00
-- url     : https://prove2.me/submissions/6243cd35-87a5-4f80-a6f9-08fdf4aecea5

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV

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
theorem _root_.solution (a : Fin r) : epsI k r (eI k r a) = 1 := by
  have h1 : ¬ ((eI k r a).val = r + k) := by rw [eI_val]; omega
  unfold epsI
  rw [if_neg h1]
end PI.UnitaryGroupMassFormula.DLm.NBk
