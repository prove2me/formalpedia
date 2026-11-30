-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.herm_Hpk_of_inWb_eq_sum_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:46.497207+00:00
-- url     : https://prove2.me/submissions/06b19be5-de0d-47c1-8586-3ae9ae0c2494

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_36.hex_af.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_mulVec
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_46.hex_3b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_wI
import Theorems.hex_bf.hex_86.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_wI
import Theorems.hex_8b.hex_de.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_inWb_eI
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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v z = ∑ j, star (z (wI k r j)) * (hW k j * v (wI k r j)) := by
  simp only [herm, dotProduct, Pi.star_apply, Hpk_mulVec]
  rw [sum_split]
  simp only [inWb_eI hz, inWb_esI hz, star_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    piI_wI, epsI_wI]
end PI.UnitaryGroupMassFormula.DLm.NBk
