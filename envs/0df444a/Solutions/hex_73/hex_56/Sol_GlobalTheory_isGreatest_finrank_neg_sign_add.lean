-- Prove2me | solution 1 for GlobalTheory.isGreatest_finrank_neg_sign_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:14:44.262509+00:00
-- url     : https://prove2.me/submissions/64f5778f-6779-4fb2-846f-2fb746815f7d

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_08.hex_6c.Thm_GlobalTheory_isGreatest_finrank_pos_sign_add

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
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (n → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → (x ⬝ᵥ (diagonal j + E) *ᵥ star x).re < 0}
      (Finset.univ.filter fun k => j k = -1).card := by
  have h := isGreatest_finrank_pos_sign_add (j := -j) (E := -E)
    (fun k => by rcases hj k with h | h <;> simp [h]) (by rwa [norm_neg])
  have h1 : diagonal (-j) + -E = -(diagonal j + E) := by
    rw [neg_add, diagonal_neg]
    rfl
  simpa only [h1, neg_mulVec, dotProduct_neg, Complex.neg_re, Left.neg_pos_iff, Pi.neg_apply,
    neg_eq_iff_eq_neg] using h
end GlobalTheory
