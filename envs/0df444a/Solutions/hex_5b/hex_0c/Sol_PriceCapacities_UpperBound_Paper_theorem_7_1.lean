-- Prove2me | solution 1 for PriceCapacities.UpperBound.Paper.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:38:05.678014+00:00
-- url     : https://prove2.me/submissions/281908aa-cd61-44c6-be6b-d225ff34fcb1

import Theorems.hex_b0.hex_81.Thm_PriceCapacities_UpperBound_theorem_7_1
import Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
open CapCoreset

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDoublingDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C :=
  PriceCapacities.UpperBound.theorem_7_1 PriceCapacities.UpperBound.proposition_5_7
