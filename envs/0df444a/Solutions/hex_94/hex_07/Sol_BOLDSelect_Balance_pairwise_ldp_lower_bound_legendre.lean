-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_ldp_lower_bound_legendre
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:22:52.378541+00:00
-- url     : https://prove2.me/submissions/e775d975-b16c-4bdf-a883-f2bd8aaf2636

import Theorems.hex_4c.hex_8a.Thm_BOLDSelect_Balance_pairwise_ldp_lower_bound
import Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y))) (δ : ℝ) (hδ : 0 < δ)
    (hv : deriv (cgf id (F x)) l₁ + 2 * δ ≤ deriv (cgf id (F y)) l₂)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * ((BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) (deriv (cgf id (F x)) l₁)).toReal +
            |l₁| * δ) + α₂ * ((BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) (deriv (cgf id (F y)) l₂)).toReal +
            |l₂| * δ) + η)))) ≤
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} := by
  have hFx : IsProbabilityMeasure (F x) := by
    rw [← hW.law x 0]; exact Measure.isProbabilityMeasure_map (hW.meas x 0).aemeasurable
  have hFy : IsProbabilityMeasure (F y) := by
    rw [← hW.law y 0]; exact Measure.isProbabilityMeasure_map (hW.meas y 0).aemeasurable
  rw [legendre_logMGF_at_tilted_mean (F x) l₁ hl₁, legendre_logMGF_at_tilted_mean (F y) l₂ hl₂,
    EReal.toReal_coe, EReal.toReal_coe]
  exact pairwise_ldp_lower_bound P F W hW x y hxy l₁ l₂ hl₁ hl₂ δ hδ hv m₁ m₂ α₁ α₂ hα₁ hα₂
    hm₁ hm₂ η hη


