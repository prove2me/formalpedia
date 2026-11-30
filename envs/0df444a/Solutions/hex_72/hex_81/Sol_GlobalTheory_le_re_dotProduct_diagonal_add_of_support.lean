-- Prove2me | solution 1 for GlobalTheory.le_re_dotProduct_diagonal_add_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:21.590104+00:00
-- url     : https://prove2.me/submissions/1881d027-9156-4763-a111-a16a5063a418

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_0b.hex_80.Thm_GlobalTheory_norm_dotProduct_mulVec_star_le
import Theorems.hex_cd.hex_5b.Thm_GlobalTheory_dotProduct_diagonal_mulVec_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (E : Matrix n n ℂ) {x : n → ℂ}
    (hx : ∀ k, x k ≠ 0 → j k = 1) :
    (1 - ‖E‖) * ∑ k, ‖x k‖ ^ 2 ≤ (x ⬝ᵥ (diagonal j + E) *ᵥ star x).re := by
  have h1 : (x ⬝ᵥ diagonal j *ᵥ star x).re = ∑ k, ‖x k‖ ^ 2 := by
    rw [dotProduct_diagonal_mulVec_star, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : x k = 0
    · simp [h]
    · rw [hx k h, one_mul, Complex.ofReal_re]
  have h2 := norm_dotProduct_mulVec_star_le E x
  have h3 := abs_le.1 (Complex.abs_re_le_norm (x ⬝ᵥ E *ᵥ star x))
  rw [add_mulVec, dotProduct_add, Complex.add_re, h1]
  linarith [h3.1]
end GlobalTheory
