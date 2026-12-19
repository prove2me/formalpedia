-- Prove2me | solution 1 for Gaps246.prime_distribution_below_half
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:43:48.627897+00:00
-- url     : https://prove2.me/submissions/53c5a9f4-ec14-4b57-8b4e-1a893d9054c6

import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Theorems.hex_53.hex_8a.Thm_ElliottHalberstam_primeGapsBombieriVinogradov

theorem solution (θ : ℝ) (hθ : θ < 1 / 2) :
    Nat.HasLevelOfDistribution Set.univ θ 1 ∧ Nat.HasLevelOfDistribution Nat.Prime θ 1 := by
  have hb : BombieriVinogradov := ElliottHalberstam.primeGapsBombieriVinogradov
  exact ⟨hb.hasLevelOfDistribution hθ, hasLevelOfDistribution_Prime hb hθ⟩
