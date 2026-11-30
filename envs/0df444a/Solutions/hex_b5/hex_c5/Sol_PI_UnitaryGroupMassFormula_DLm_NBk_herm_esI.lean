-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.herm_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:54:25.32577+00:00
-- url     : https://prove2.me/submissions/152ad8d2-7265-4599-b80f-2200d8298f81

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_36.hex_af.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_mulVec
import Theorems.hex_6c.hex_e5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_esI
import Theorems.hex_e1.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_esI
import Theorems.hex_98.hex_22.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_star_ite_one_zero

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
theorem _root_.solution (v : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    herm (Hpk k r) v (bvec (esI k r a)) = v (eI k r a) := by
  simp only [herm, dotProduct, Pi.star_apply, bvec, Pi.single_apply, star_ite_one_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Hpk_mulVec, piI_esI, epsI_esI]
end PI.UnitaryGroupMassFormula.DLm.NBk
