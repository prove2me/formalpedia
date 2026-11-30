-- Prove2me | solution 1 for Formalism.L2.Th1.F2.fe_of_isTheta0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:52.062415+00:00
-- url     : https://prove2.me/submissions/27737fd2-a84a-4323-aac8-308d45fb61fe

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
import Theorems.hex_3d.hex_16.Thm_Formalism_L2_Th1_F2_cm_sign_eq_one_or_neg_one
import Theorems.hex_be.hex_98.Thm_Formalism_L2_Th1_F2_thetaTranslationOperator_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution (d : ℕ) (L : PeriodPair) (G : ℂ → ℂ) (hG : IsTheta0 d L.lattice.toAddSubgroup G) (x : ℂ)
    (hx : x ∈ L.lattice) (z : ℂ) : G (z + x) = al1 d L.lattice.toAddSubgroup x * ee L z x * G z := by
  have h := hG.2.1 x hx z
  rw [thetaTranslationOperator_apply] at h
  unfold F.opU at h
  have hsq : al1 d L.lattice.toAddSubgroup x * al1 d L.lattice.toAddSubgroup x = 1 := by
    rcases cm_sign_eq_one_or_neg_one d L.lattice.toAddSubgroup x with h | h <;> rw [h] <;> norm_num
  have hexp : ee L z x * Complex.exp (-(Real.pi : ℂ) * F.herm L z x - (Real.pi : ℂ) * F.herm L x x / 2) = 1 := by
    unfold ee
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  rw [← h]
  linear_combination (-(al1 d L.lattice.toAddSubgroup x * al1 d L.lattice.toAddSubgroup x) * G (z + x)) * hexp
    - G (z + x) * hsq
end Formalism.L2.Th1.F2
