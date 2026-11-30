-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.epsI_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:28:35.066699+00:00
-- url     : https://prove2.me/submissions/3f78c71b-f439-416d-af00-826599629f9e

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
theorem _root_.solution (j : Fin (k + 1)) : epsI k r (wI k r j) = hW k j := by
  unfold epsI hW
  by_cases h : j.val = k
  · have h1 : (wI k r j).val = r + k := by rw [wI_val]; omega
    rw [if_pos h1, if_pos h]
  · have h1 : ¬ (wI k r j).val = r + k := by rw [wI_val]; omega
    rw [if_neg h1, if_neg h]
end PI.UnitaryGroupMassFormula.DLm.NBk
