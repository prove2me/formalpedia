-- Prove2me | solution 1 for EthierKurtz.levy_type_martingale_marginal_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:46:09.802155+00:00
-- url     : https://prove2.me/submissions/5f0382ea-239c-43b5-aca4-ab94b27aa197

import Theorems.hex_d0.hex_cd.Thm_EthierKurtz_levy_type_rcll_modification
import Theorems.hex_8f.hex_61.Thm_EthierKurtz_levy_type_rcll_marginal_unique

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by
  intro Ω₁ m₁ P₁ hP₁ X₁ hX₁ Ω₂ m₂ P₂ hP₂ X₂ hX₂ t
  obtain ⟨Y₁, hr₁, hl₁, he₁, hY₁⟩ := EthierKurtz.levy_type_rcll_modification d a b ν ha hb hbounded
    hsym hpos hfinite hsetwise μ Ω₁ m₁ P₁ hP₁ X₁ hX₁
  obtain ⟨Y₂, hr₂, hl₂, he₂, hY₂⟩ := EthierKurtz.levy_type_rcll_modification d a b ν ha hb hbounded
    hsym hpos hfinite hsetwise μ Ω₂ m₂ P₂ hP₂ X₂ hX₂
  have key := EthierKurtz.levy_type_rcll_marginal_unique d a b ν ha hb hbounded hsym hpos hfinite
    hsetwise μ Ω₁ m₁ P₁ hP₁ Y₁ hr₁ hl₁ hY₁ Ω₂ m₂ P₂ hP₂ Y₂ hr₂ hl₂ hY₂ t
  rw [Measure.map_congr (he₁ t), Measure.map_congr (he₂ t)]
  exact key
