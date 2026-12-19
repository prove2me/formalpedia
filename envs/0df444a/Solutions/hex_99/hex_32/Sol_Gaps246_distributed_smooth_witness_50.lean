-- Prove2me | solution 1 for Gaps246.distributed_smooth_witness_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:45:15.546761+00:00
-- url     : https://prove2.me/submissions/53661163-667b-417b-807a-6be8d8c1f70b

import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Theorems.hex_92.hex_fc.Thm_Gaps246_smooth_witness_50
import Theorems.hex_74.hex_24.Thm_Gaps246_prime_distribution_below_half

open MeasureTheory Gaps246
theorem solution :
    ∃ ε θ : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ < 1 / 2 ∧
      1 + ε < 1 / θ ∧ Nat.HasLevelOfDistribution Set.univ θ 1 ∧
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 ε ∧
      ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧ (1 + ε) * θ < 1 ∧
        (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) <
          (θ / 2 - δ) * (∑ m, jEps 50 ε m F) := by
  obtain ⟨ε, θ, hε, hε1, hθ, hhalf, hroom, hF⟩ := Gaps246.smooth_witness_50
  exact ⟨ε, θ, hε, hε1, ⟨hθ, lt_trans hhalf (by norm_num)⟩, hhalf, hroom,
    (Gaps246.prime_distribution_below_half θ hhalf).1, hF⟩
