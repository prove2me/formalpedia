-- Prove2me | solution 1 for GlobalTheory.abs_log_norm_det_gram_exp_submatrix_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:02:38.184922+00:00
-- url     : https://prove2.me/submissions/3247c3be-0c12-44a4-9bc5-0f6214072531

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_l2_opNorm_diagonal_sign_le
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_l2_opNorm_submatrix_le
import Theorems.hex_57.hex_46.Thm_GlobalTheory_norm_trace_le_card_mul_l2_opNorm
import Theorems.hex_fd.hex_ff.Thm_GlobalTheory_abs_log_norm_det_sign_add_sub_re_trace_le_of_le
import Theorems.hex_e7.hex_01.Thm_GlobalTheory_l2_opNorm_gram_exp_sub_sub_le
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_l2_opNorm_gram_exp_sub_le
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_submatrix_eq_diagonal_add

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
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {u : Matrix n n ℂ} (hu0 : ∀ k, u k k = 0) {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10)
    {e : m → n} (he : Function.Injective e) :
    (((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e).det ≠ 0 ∧
      |Real.log ‖(((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e).det‖| ≤
        5.7 * Fintype.card m * ρ ^ 2 := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hu
  have h1 := l2_opNorm_gram_exp_sub_le hj hu hρ
  have h2 := l2_opNorm_gram_exp_sub_sub_le hj hu hρ
  set G := (exp u)ᵀ * diagonal j * (exp u).map star with hG
  have hj' : ∀ a, (j ∘ e) a = 1 ∨ (j ∘ e) a = -1 := fun a => hj (e a)
  obtain ⟨h3, h4⟩ := abs_log_norm_det_sign_add_sub_re_trace_le_of_le hj'
    ((l2_opNorm_submatrix_le _ he).trans h1) (by linarith)
  rw [submatrix_eq_diagonal_add j G he]
  refine ⟨h3, ?_⟩
  have h5 : (diagonal (j ∘ e) * (G - diagonal j).submatrix e e).trace =
      (diagonal (j ∘ e) * (G - diagonal j -
        (uᵀ * diagonal j + diagonal j * u.map star)).submatrix e e).trace := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hu0]
  have h6 : ‖diagonal (j ∘ e) * (G - diagonal j -
        (uᵀ * diagonal j + diagonal j * u.map star)).submatrix e e‖ ≤ 2.2 * ρ ^ 2 := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [← one_mul (2.2 * ρ ^ 2)]
    exact mul_le_mul (l2_opNorm_diagonal_sign_le hj') ((l2_opNorm_submatrix_le _ he).trans h2)
      (norm_nonneg _) zero_le_one
  have h7 : |(diagonal (j ∘ e) * (G - diagonal j).submatrix e e).trace.re| ≤
      Fintype.card m * (2.2 * ρ ^ 2) := by
    rw [h5]
    refine (Complex.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans ?_)
    gcongr
  have h8 : (Fintype.card m : ℝ) * (2.3 * ρ) ^ 2 / (2 * (1 - 2.3 * ρ)) ≤
      Fintype.card m * (3.5 * ρ ^ 2) := by
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ρ, mul_le_mul_of_nonneg_left hρ (sq_nonneg ρ)]
  have h9 := abs_sub_abs_le_abs_sub
    (Real.log ‖(diagonal (j ∘ e) + (G - diagonal j).submatrix e e).det‖)
    (diagonal (j ∘ e) * (G - diagonal j).submatrix e e).trace.re
  linarith
end GlobalTheory
