-- Prove2me | solution 1 for Gaps246.smooth_witness_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:30:56.863311+00:00
-- url     : https://prove2.me/submissions/d0710619-d084-43be-9067-1f6e176974e6

import Theorems.hex_ef.hex_e4.Thm_Gaps246_smooth_of_explicit50
import Theorems.hex_36.hex_52.Thm_PrimeGaps_existsEpsCert50
open MeasureTheory Gaps246
theorem solution :
    ∃ ε θ : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < θ ∧ θ < 1 / 2 ∧ 1 + ε < 1 / θ ∧
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 ε ∧
      ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧ (1 + ε) * θ < 1 ∧
        (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) <
          (θ / 2 - δ) * (∑ m, jEps 50 ε m F) := by
  exact Gaps246.smooth_of_explicit50 PrimeGaps.existsEpsCert50
