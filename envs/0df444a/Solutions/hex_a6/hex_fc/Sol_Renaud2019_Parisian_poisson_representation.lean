-- Prove2me | solution 1 for Renaud2019.Parisian.poisson_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:42:40.238273+00:00
-- url     : https://prove2.me/submissions/28902a34-5c5b-45a2-8f23-02b581b9abde

import Theorems.hex_69.hex_56.Thm_Renaud2019_Parisian_Bridges_poissonClockExists
import Theorems.hex_ab.hex_d4.Thm_Renaud2019_Parisian_Bridges_poissonPolicyEquivalence
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

open Renaud2019.Parisian

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    (∃ (Q : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0),
      IsPoissonClock Q p T) ∧
    ∀ {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
      (T : ℕ → Ξ → ℝ≥0), IsPoissonClock Q p T →
      ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      (∀ (ω : Ω) (s : ℝ≥0),
        Q {η | (s : ℝ≥0∞) < poissonRuin (riskProcess L x D) T ω η} =
          ENNReal.ofReal (Real.exp (-p*(negativeOccupation (riskProcess L x D) s ω).toReal))) ∧
      poissonPolicyValue Q T L q x D = clockPolicyValue L p q x D := by
  exact ⟨Bridges.poissonClockExists p hp, Bridges.poissonPolicyEquivalence L hL p q hp hq⟩
