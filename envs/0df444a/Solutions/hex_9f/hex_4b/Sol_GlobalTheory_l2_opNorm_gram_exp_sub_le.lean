-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_gram_exp_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:16:43.352933+00:00
-- url     : https://prove2.me/submissions/cc28311f-e1d7-46fd-8ee4-9af8af579bdb

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_l2_opNorm_diagonal_sign_le
import Theorems.hex_52.hex_07.Thm_GlobalTheory_l2_opNorm_map_star
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_l2_opNorm_transpose
import Theorems.hex_e7.hex_01.Thm_GlobalTheory_l2_opNorm_gram_exp_sub_sub_le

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
    {u : Matrix n n ℂ} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10) :
    ‖(exp u)ᵀ * diagonal j * (exp u).map star - diagonal j‖ ≤ 2.3 * ρ := by
  have h := l2_opNorm_gram_exp_sub_sub_le hj hu hρ
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hu
  have hJ := l2_opNorm_diagonal_sign_le hj
  have hl : ‖uᵀ * diagonal j‖ ≤ ‖u‖ := by
    have := l2_opNorm_mul uᵀ (diagonal j)
    rw [l2_opNorm_transpose] at this
    nlinarith [norm_nonneg u]
  have hr : ‖diagonal j * u.map star‖ ≤ ‖u‖ := by
    have := l2_opNorm_mul (diagonal j) (u.map star)
    rw [l2_opNorm_map_star] at this
    nlinarith [norm_nonneg u]
  have h1 := norm_add_le (uᵀ * diagonal j) (diagonal j * u.map star)
  have h2 := norm_le_insert' ((exp u)ᵀ * diagonal j * (exp u).map star - diagonal j)
    (uᵀ * diagonal j + diagonal j * u.map star)
  nlinarith
end GlobalTheory
