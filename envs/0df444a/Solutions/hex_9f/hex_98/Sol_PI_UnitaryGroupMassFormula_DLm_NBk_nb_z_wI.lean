-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_z_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:54.865348+00:00
-- url     : https://prove2.me/submissions/3b7bce43-0abe-43cf-8f22-09d45eb7c2e0

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_c3.hex_43.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_we
import Theorems.hex_f3.hex_db.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ww
import Theorems.hex_8e.hex_30.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ws
import Theorems.hex_ff.hex_53.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_inWb_esI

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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (j : Fin (k + 1)) :
    (unipotentBlockMatrix k r Bm S *ᵥ z) (wI k r j) = z (wI k r j) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_split]
  simp only [nb_we, nb_ww, nb_ws, inWb_esI hz, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
end PI.UnitaryGroupMassFormula.DLm.NBk
