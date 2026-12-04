-- Prove2me | solution 1 for GlobalTheory.signature_submatrix_of_norm_sub_sign_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:53:02.389649+00:00
-- url     : https://prove2.me/submissions/a2e7c1bb-2dc8-45bb-8802-197b0f16e396

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_l2_opNorm_submatrix_le
import Theorems.hex_93.hex_fb.Thm_GlobalTheory_posDef_submatrix_diagonal_add
import Theorems.hex_44.hex_08.Thm_GlobalTheory_posDef_neg_submatrix_diagonal_add
import Theorems.hex_08.hex_6c.Thm_GlobalTheory_isGreatest_finrank_pos_sign_add
import Theorems.hex_73.hex_56.Thm_GlobalTheory_isGreatest_finrank_neg_sign_add
import Theorems.hex_12.hex_a3.Thm_GlobalTheory_card_eigenvalues_sign_add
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
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (h : ‖G - diagonal j‖ < 1)
    {e : m → n} (he : Function.Injective e) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → 0 < (x ⬝ᵥ G.submatrix e e *ᵥ star x).re}
      (Finset.univ.filter fun a => j (e a) = 1).card ∧
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → (x ⬝ᵥ G.submatrix e e *ᵥ star x).re < 0}
      (Finset.univ.filter fun a => j (e a) = -1).card ∧
    (Finset.univ.filter fun a => 0 < (hG.submatrix e).eigenvalues a).card =
      (Finset.univ.filter fun a => j (e a) = 1).card ∧
    (Finset.univ.filter fun a => (hG.submatrix e).eigenvalues a < 0).card =
      (Finset.univ.filter fun a => j (e a) = -1).card ∧
    ((∀ a, j (e a) = 1) → (G.submatrix e e).PosDef) ∧
    ((∀ a, j (e a) = -1) → (-G.submatrix e e).PosDef) := by
  have hj' : ∀ a, (j ∘ e) a = 1 ∨ (j ∘ e) a = -1 := fun a => hj (e a)
  have h1 := (l2_opNorm_submatrix_le _ he).trans_lt h
  have hJ : (diagonal j).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by
      ext k
      rcases hj k with h | h <;> simp [h])
  have h2 := fun h' => posDef_submatrix_diagonal_add (j := j) (hG.sub hJ) h he h'
  have h3 := fun h' => posDef_neg_submatrix_diagonal_add (j := j) (hG.sub hJ) h he h'
  rw [add_sub_cancel] at h2 h3
  have h4 := isGreatest_finrank_pos_sign_add hj' h1
  have h5 := isGreatest_finrank_neg_sign_add hj' h1
  have h6 := card_eigenvalues_sign_add hj' h1
  rw [← submatrix_eq_diagonal_add j G he] at h4 h5 h6
  exact ⟨h4, h5, (h6 _).1, (h6 _).2, h2, h3⟩
end GlobalTheory
