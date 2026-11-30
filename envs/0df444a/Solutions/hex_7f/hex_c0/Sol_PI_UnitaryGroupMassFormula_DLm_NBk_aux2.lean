-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.aux2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:41.807899+00:00
-- url     : https://prove2.me/submissions/dd3725dd-9863-4609-8daa-55fc8135a18a

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_3c.hex_63.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_hW_sq
import Theorems.hex_9a.hex_01.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_star_hW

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
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (x : ℂ) (j : Fin (k + 1)) : star (-hW k j * star x) * hW k j + x = 0 := by
  rw [star_mul', star_neg, star_star, star_hW]
  linear_combination (-x) * hW_sq j
end PI.UnitaryGroupMassFormula.DLm.NBk
