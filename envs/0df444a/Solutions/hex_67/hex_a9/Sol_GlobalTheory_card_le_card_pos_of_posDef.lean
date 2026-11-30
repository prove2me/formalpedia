-- Prove2me | solution 1 for GlobalTheory.card_le_card_pos_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:54.760722+00:00
-- url     : https://prove2.me/submissions/7c5cd42a-29a6-4db0-9e9d-95a117ed8928

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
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
theorem _root_.solution (d : n → ℝ) (Q : Matrix n m ℂ)
    (h : (Qᴴ * diagonal (fun k => (d k : ℂ)) * Q).PosDef) :
    Fintype.card m ≤ (Finset.univ.filter fun k => 0 < d k).card := by
  set S := Finset.univ.filter fun k => 0 < d k with hS
  let f : (m → ℂ) →ₗ[ℂ] (S → ℂ) := (LinearMap.funLeft ℂ ℂ (Subtype.val : S → n)).comp Q.mulVecLin
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have h1 := (Complex.pos_iff.1 (h.dotProduct_mulVec_pos hx0)).1
    have h2 : star x ⬝ᵥ (Qᴴ * diagonal (fun k => (d k : ℂ)) * Q) *ᵥ x =
        star (Q *ᵥ x) ⬝ᵥ diagonal (fun k => (d k : ℂ)) *ᵥ star (star (Q *ᵥ x)) := by
      rw [star_star, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [h2, dotProduct_diagonal_mulVec_star, Complex.re_sum] at h1
    refine h1.not_ge (Finset.sum_nonpos fun k _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases hk : 0 < d k
    · have : (Q *ᵥ x) k = 0 := congrFun hx ⟨k, by simpa [hS] using hk⟩
      simp [this]
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (by positivity)
  simpa using LinearMap.finrank_le_finrank_of_injective hf
end GlobalTheory
