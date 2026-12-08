-- Prove2me | solution 1 for BOLDSelect.Balance.general_pics_rate_le_optimal_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:01:46.78779+00:00
-- url     : https://prove2.me/submissions/799a1441-fab9-4f0e-9030-f7a7ed8a24cc

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_34.hex_b2.Thm_BOLDSelect_Balance_general_optimal_allocation_exists
import Theorems.hex_16.hex_43.Thm_BOLDSelect_Balance_pairwise_rate_min_at_balanced_tilt

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (hne : ∃ x, x ≠ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (hnd : ∀ x, ∀ c : ℝ, Fam x (μ x) {c}ᶜ ≠ 0) :
    ∃ q : Fin M → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
      ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 →
      ∀ (lstar l u : Fin M → ℝ),
        (∀ x, x ≠ xstar → lstar x ∈ interior (integrableExpSet id (Fam xstar (μ xstar)))) →
        (∀ x, x ≠ xstar → l x ∈ interior (integrableExpSet id (Fam x (μ x)))) →
        (∀ x, x ≠ xstar → deriv (cgf id (Fam xstar (μ xstar))) (lstar x) = u x) →
        (∀ x, x ≠ xstar → deriv (cgf id (Fam x (μ x))) (l x) = u x) →
        (∀ x, x ≠ xstar → β xstar * lstar x + β x * l x = 0) →
        (∀ x, x ≠ xstar → 0 ≤ l x) →
      ∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (β x))) →
      let R := ⨅ x : {x : Fin M // x ≠ xstar},
        (β xstar * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (Fam xstar (μ xstar)) id) (u x)).toReal +
        β x * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (Fam x (μ x)) id) (u x)).toReal)
      Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
            (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 R) ∧
        ENNReal.ofReal R ≤ ⨅ x : {x : Fin M // x ≠ xstar},
          ⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (q x) * rateE Fam x v (μ x) := by
  obtain ⟨q, hq, hq1, hopt⟩ := general_optimal_allocation_exists Fam hFam μ Θ a b hΘ hA1 hA2
    xstar hxstar hH hne
  refine ⟨q, hq, hq1, fun β hβ hβ1 lstar l u hlstar hl hustar hu hbal hl0 N hN => ?_⟩
  intro R
  refine ⟨pics_rate_general P (fun x => Fam x (μ x)) W hW xstar hne hnd N β hβ hN lstar l u
    hlstar hl hustar hu hbal hl0, ?_⟩
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  refine le_iInf fun x => ?_
  obtain ⟨y, hy, hle⟩ := hopt β (fun z => (hβ z).le) hβ1 x.1 x.2
  refine le_trans ?_ hle
  have := hFam xstar (μ xstar)
  have := hFam y (μ y)
  have hmb := pairwise_rate_min_at_balanced_tilt (Fam xstar (μ xstar)) (Fam y (μ y))
    (lstar y) (l y) (u y) (hlstar y hy) (hl y hy) (hustar y hy) (hu y hy) (β xstar) (β y)
    (hβ xstar).le (hβ y).le (hbal y hy)
  have hval := hmb.2 {u y} rfl
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left] at hval
  have hterm : β xstar * (BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF (Fam xstar (μ xstar)) id) (u y)).toReal +
      β y * (BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF (Fam y (μ y)) id) (u y)).toReal =
      β xstar * (lstar y * u y - cgf id (Fam xstar (μ xstar)) (lstar y)) +
        β y * (l y * u y - cgf id (Fam y (μ y)) (l y)) := by
    rw [← hustar y hy, legendre_logMGF_at_tilted_mean _ _ (hlstar y hy), hustar y hy,
      ← hu y hy, legendre_logMGF_at_tilted_mean _ _ (hl y hy), hu y hy,
      EReal.toReal_coe, EReal.toReal_coe]
  calc ENNReal.ofReal R
      ≤ ENNReal.ofReal (β xstar * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (Fam xstar (μ xstar)) id) (u y)).toReal +
        β y * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (Fam y (μ y)) id) (u y)).toReal) :=
        ENNReal.ofReal_le_ofReal (ciInf_le (f := fun x : {x : Fin M // x ≠ xstar} =>
          β xstar * (BellWilliams2001.ThresholdPolicy.legendre
            (BellWilliams2001.ThresholdPolicy.logMGF (Fam xstar (μ xstar)) id) (u x)).toReal +
          β x * (BellWilliams2001.ThresholdPolicy.legendre
            (BellWilliams2001.ThresholdPolicy.logMGF (Fam x (μ x)) id) (u x)).toReal)
          (Finite.bddBelow_range _) ⟨y, hy⟩)
    _ = ENNReal.ofReal (β xstar) * rateE Fam xstar (u y) (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y (u y) (μ y) := by
        rw [hterm, ← hval]; simp only [rateE, rateI]
    _ ≤ ⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y) :=
        le_iInf₂ fun v _ => by simpa only [rateE, rateI] using hmb.1 v


