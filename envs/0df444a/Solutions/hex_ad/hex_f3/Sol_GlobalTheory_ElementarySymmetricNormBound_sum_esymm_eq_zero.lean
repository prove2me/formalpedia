-- Prove2me | solution 1 for GlobalTheory.ElementarySymmetricNormBound.sum_esymm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:00.867948+00:00
-- url     : https://prove2.me/submissions/20a40d50-b9c1-4ab8-9576-891540844338

import Mathlib
import Definitions.hex_e4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUnitLeOfEsymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ElementarySymmetricNormBound
open Polynomial
namespace GlobalTheory.ElementarySymmetricNormBound
theorem _root_.solution (s : Multiset ℂ) (x : ℂ) (hx : x ∈ s) :
    ∑ j ∈ Finset.range (Multiset.card s + 1),
      (-1) ^ j * (s.esymm j * x ^ (Multiset.card s - j)) = 0 := by
  have h := congrArg (Polynomial.eval x) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_finset_sum] at h
  simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one] at h
  rw [← h]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x, hx, sub_self x⟩)
end GlobalTheory.ElementarySymmetricNormBound
