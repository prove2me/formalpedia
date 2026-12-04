-- Prove2me | solution 1 for GlobalTheory.gram_exp_submatrix_logDet_and_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:10.338039+00:00
-- url     : https://prove2.me/submissions/ddf8a38f-f0e7-4232-972a-c56341313f74

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_f0.hex_d7.Thm_GlobalTheory_isHermitian_transpose_mul_sign_mul_map_star
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_l2_opNorm_gram_exp_sub_le
import Theorems.hex_62.hex_54.Thm_GlobalTheory_abs_log_norm_det_gram_exp_submatrix_le
import Theorems.hex_4c.hex_97.Thm_GlobalTheory_signature_submatrix_of_norm_sub_sign_lt_one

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
    {e : m → n} (he : Function.Injective e) {B : Matrix m m ℂ}
    (hB : B = ((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e) :
    B.det ≠ 0 ∧ |Real.log ‖B.det‖| ≤ 11 * Fintype.card n * ρ ^ 2 ∧
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → 0 < (x ⬝ᵥ B *ᵥ star x).re}
      (Finset.univ.filter fun a => j (e a) = 1).card ∧
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → (x ⬝ᵥ B *ᵥ star x).re < 0}
      (Finset.univ.filter fun a => j (e a) = -1).card ∧
    (∃ hH : B.IsHermitian,
      (Finset.univ.filter fun a => 0 < hH.eigenvalues a).card =
        (Finset.univ.filter fun a => j (e a) = 1).card ∧
      (Finset.univ.filter fun a => hH.eigenvalues a < 0).card =
        (Finset.univ.filter fun a => j (e a) = -1).card) ∧
    ((∀ a, j (e a) = 1) → B.PosDef) ∧ ((∀ a, j (e a) = -1) → (-B).PosDef) := by
  subst hB
  obtain ⟨h1, h2⟩ := abs_log_norm_det_gram_exp_submatrix_le hj hu0 hu hρ he
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := signature_submatrix_of_norm_sub_sign_lt_one hj
    (isHermitian_transpose_mul_sign_mul_map_star hj (exp u))
    ((l2_opNorm_gram_exp_sub_le hj hu hρ).trans_lt (by linarith)) he
  refine ⟨h1, h2.trans ?_, h3, h4, ⟨_, h5, h6⟩, h7, h8⟩
  have : (Fintype.card m : ℝ) ≤ Fintype.card n := by
    exact_mod_cast Fintype.card_le_of_injective e he
  gcongr
  norm_num
end GlobalTheory
