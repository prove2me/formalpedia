-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.eval_detE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:22.392706+00:00
-- url     : https://prove2.me/submissions/3a03044f-a2f0-436a-8098-98f4b30d5613

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
import Theorems.hex_e4.hex_d7.Thm_GlobalTheory_AltCoeffPow_detE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) (v : Fin N → ℝ) :
    eval v (detE n) = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j, dv 0 (n (σ j)) (v j) := by
  rw [detE_eq, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [dv, Finset.prod_mul_distrib, mul_assoc]
end GlobalTheory.AltCoeffPow
