-- Prove2me | solution 1 for IDPDilation.theorem_21_dual_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:27:31.181135+00:00
-- url     : https://prove2.me/submissions/8f794d05-f240-4b87-b7ae-da4b6f13fc70

import Mathlib
import Theorems.hex_fc.hex_17.Thm_IDPDilation_theorem_21_strong_duality

theorem solution {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) :
    (∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) ∧
    ∀ y : Fin k → ℝ, (∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) →
      ∃ (x : Fin nR → ℝ) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
        (X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ∧
        (zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) ∧
        c ⬝ᵥ x = bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ∧
        (∀ x' : Fin nR → ℝ, X.mulVec x' = bR → Y.mulVec x' = y → 0 ≤ x' → x' ≤ uR →
          c ⬝ᵥ x ≤ c ⬝ᵥ x') ∧
        (∀ (zX' : Fin mR → ℝ) (zY' : Fin k → ℝ) (zu' : Fin nR → ℝ), zu' ≤ 0 →
          X.transpose.mulVec zX' + Y.transpose.mulVec zY' + zu' ≤ c →
          bR ⬝ᵥ zX' + y ⬝ᵥ zY' + uR ⬝ᵥ zu' ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) := by
  have hP : ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c := by
    refine ⟨0, 0, fun j => min (c j) 0, fun j => min_le_right _ _, ?_⟩
    intro j
    simp only [Matrix.mulVec_zero, zero_add, Pi.add_apply, Pi.zero_apply]
    exact min_le_left _ _
  exact ⟨hP, fun y hy => IDPDilation.theorem_21_strong_duality X Y bR uR c y hy hP⟩
