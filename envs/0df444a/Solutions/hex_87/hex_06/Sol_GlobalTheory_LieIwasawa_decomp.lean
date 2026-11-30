-- Prove2me | solution 1 for GlobalTheory.LieIwasawa.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:39.512794+00:00
-- url     : https://prove2.me/submissions/b89ee4df-f701-4ae1-985d-c283255357c2

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Theorems.hex_99.hex_67.Thm_GlobalTheory_LieIwasawa_decomp_of_involution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LieIwasawa
variable {n : ℕ}
namespace GlobalTheory.LieIwasawa
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (D : Matrix (Fin n) (Fin n) ℂ),
    D = Matrix.diagonal (fun i => if ε i then 1 else -1) →
    ∀ x : Fin n → ℂ, star x ⬝ᵥ D *ᵥ x = 0 → ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ * D + D * X = 0 →
      ∃ (Z : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), Zᴴ = -Z ∧ Zᴴ * D + D * Z = 0 ∧
        (X - Z) *ᵥ x = c • x := by
  intro n ε D hD x hx X hX
  refine decomp_of_involution D ?_ ?_ x hx X hX
  · rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : ε i <;> simp [h]
  · rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : ε i <;> simp [h]
end GlobalTheory.LieIwasawa
