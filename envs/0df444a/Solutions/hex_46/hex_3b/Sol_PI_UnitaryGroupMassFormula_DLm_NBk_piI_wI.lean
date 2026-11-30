-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.piI_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:16:36.631483+00:00
-- url     : https://prove2.me/submissions/fd8f164c-761f-4638-8f4e-b37af0bdcab1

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
theorem _root_.solution (j : Fin (k + 1)) : piI k r (wI k r j) = wI k r j := Fin.ext (by
  rw [piI_val]
  have h1 : r ≤ (wI k r j).val ∧ (wI k r j).val ≤ r + k := by rw [wI_val]; omega
  rw [if_pos h1])
end PI.UnitaryGroupMassFormula.DLm.NBk
