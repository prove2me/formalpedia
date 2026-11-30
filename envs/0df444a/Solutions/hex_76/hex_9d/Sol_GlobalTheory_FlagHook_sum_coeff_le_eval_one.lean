-- Prove2me | solution 1 for GlobalTheory.FlagHook.sum_coeff_le_eval_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:01.701337+00:00
-- url     : https://prove2.me/submissions/5dcf703e-84e7-48fe-98d2-af4ebaa1f5b6

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatioStatement
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution {σ : Type} (S : MvPolynomial σ ℝ) (hS : ∀ m, 0 ≤ S.coeff m)
    (s : Finset (σ →₀ ℕ)) : ∑ m ∈ s, S.coeff m ≤ eval (fun _ => 1) S := by
  rw [eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  classical
  calc ∑ m ∈ s, S.coeff m ≤ ∑ m ∈ s ∪ S.support, S.coeff m :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun m _ _ => hS m
    _ = ∑ m ∈ S.support, S.coeff m := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
        exact notMem_support_iff.1 hm
end GlobalTheory.FlagHook
