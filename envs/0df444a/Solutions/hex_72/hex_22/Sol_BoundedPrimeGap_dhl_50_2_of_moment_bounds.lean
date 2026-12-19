-- Prove2me | solution 1 for BoundedPrimeGap.dhl_50_2_of_moment_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:46:40.225797+00:00
-- url     : https://prove2.me/submissions/95b7fbaf-885d-4904-b6c6-0eb69b3e4e9b

import Theorems.hex_99.hex_32.Thm_Gaps246_distributed_smooth_witness_50
import Theorems.hex_c8.hex_d7.Thm_BoundedPrimeGap_dhl_two_of_positive_sieve
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem solution
    (moments : ∀ (h : Fin 50 → ℕ), StrictMono h →
      Finset.Admissible (Finset.image h Finset.univ) →
      ∀ ε θ : ℝ, 0 ≤ ε → ε ≤ 1 → θ ∈ Set.Ioo (0 : ℝ) 1 → θ < 1 / 2 →
        1 + ε < 1 / θ → Nat.HasLevelOfDistribution Set.univ θ 1 →
      ∀ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F →
        Function.support F ⊆ enlargedSimplex 50 ε →
      ∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) → (1 + ε) * θ < 1 →
      ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∀ v : ZMod (W N),
        (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        ∃ (l : (Fin 50 → ℕ) → ℝ) (c : ℝ), 0 < c ∧
          S₁ h l N v ≤ c * ((∫ x in enlargedSimplex 50 ε, (F x) ^ 2) + η) ∧
          c * ((θ / 2 - δ) * (∑ m, jEps 50 ε m F) - η) ≤ S₂ h l N v) :
    BoundedPrimeGap.DHL 50 2 := by
  obtain ⟨ε, θ, hε, hε1, hθ, hhalf, hroom, hlevel, F, hF, hsupp, δ, hδ, hscale, hgap⟩ :=
    Gaps246.distributed_smooth_witness_50
  let I := ∫ x in enlargedSimplex 50 ε, (F x) ^ 2
  let J := (θ / 2 - δ) * (∑ m, jEps 50 ε m F)
  change I < J at hgap
  let η := (J - I) / 3
  have he : 0 < η := by unfold η; linarith
  have hsep : I + η < J - η := by unfold η; linarith
  apply BoundedPrimeGap.dhl_two_of_positive_sieve
  intro h hm ha M
  obtain ⟨N, hN, hb⟩ := moments h hm ha ε θ hε hε1 hθ hhalf hroom hlevel
    F hF hsupp δ hδ hscale η he M
  refine ⟨N, hN, fun v hv => ?_⟩
  obtain ⟨l, c, hc, h₁, h₂⟩ := hb v hv
  exact ⟨l, lt_of_le_of_lt h₁ (lt_of_lt_of_le (mul_lt_mul_of_pos_left hsep hc) h₂)⟩
