-- Prove2me | solution 1 for EthierKurtz.levy_type_martingale_well_posed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:07:40.940266+00:00
-- url     : https://prove2.me/submissions/541e72c9-91cc-4baa-8f27-cdcc418b25c5

import Theorems.hex_25.hex_cb.Thm_EthierKurtz_levy_type_martingale_existence
import Theorems.hex_49.hex_ab.Thm_EthierKurtz_levy_type_martingale_marginal_unique
import Theorems.hex_58.hex_a5.Thm_EthierKurtz_levy_type_fdd_unique_of_marginal_unique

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
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X ∧
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ Q Y →
                ∀ (n : ℕ) (t : Fin n → ℝ≥0),
                  Measure.map (fun w i => X (t i) w) P =
                    Measure.map (fun w i => Y (t i) w) Q := by
  obtain ⟨Ω, m, P, hP, X, hX⟩ := EthierKurtz.levy_type_martingale_existence d a b ν ha hb
    hbounded hsym hpos hfinite hsetwise μ
  refine ⟨Ω, m, P, hP, X, hX, ?_⟩
  intro Ω' m' Q hQ Y hY n t
  have hmarg : ∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ' →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
            EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
              (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                  EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                    (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by
    intro s μ' hμ'
    have hc : Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (z.1 + s, z.2)) := by
      fun_prop
    have hm : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (z.1 + s, z.2)) :=
      hc.measurable
    obtain ⟨M, hM⟩ := hbounded
    exact EthierKurtz.levy_type_martingale_marginal_unique d _ _ _ (ha.comp hc) (hb.comp hm)
      ⟨M, fun z => hM _⟩ (fun z => hsym _) (fun z => hpos _) (fun z => hfinite _)
      (fun Γ hΓ => ⟨(hsetwise Γ hΓ).1.comp hc,
        let ⟨M', hM'⟩ := (hsetwise Γ hΓ).2; ⟨M', fun z => hM' _⟩⟩) μ'
  letI : MeasurableSpace Ω := m
  letI : MeasurableSpace Ω' := m'
  exact EthierKurtz.levy_type_fdd_unique_of_marginal_unique d a b ν hmarg μ Ω P X hX Ω' Q Y hY n t
