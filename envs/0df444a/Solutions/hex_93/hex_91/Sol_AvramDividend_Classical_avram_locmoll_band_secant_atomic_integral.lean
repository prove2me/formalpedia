-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_secant_atomic_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:06:24.959807+00:00
-- url     : https://prove2.me/submissions/cadb2315-7886-4905-a636-e9e03337b7fa

import Mathlib
import Theorems.hex_d3.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_band_atomic_integral_reindex
import Theorems.hex_1f.hex_40.Thm_AvramDividend_Classical_avram_locmoll_band_atomic_integrand_pointwise
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
    let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
    let μ := (dividendMeasure D ω).restrict S
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let F : ℝ → ℝ := fun t => Real.exp (-(q * t)) *
      (1 - Q (riskProcess X x D t.toNNReal ω)
        (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω))
    Integrable F μ →
    (∀ s : ℝ≥0, F (s : ℝ) * (rightLimit D s ω - D s ω) =
      Real.exp (-(q * (s : ℝ))) *
        ((rightLimit D s ω - D s ω) + g (x + X.X s ω - rightLimit D s ω) -
          g (riskProcess X x D s ω))) →
    (∫ t in Uᶜ, F t ∂μ) =
      ∑' s : ℝ≥0, if s ≤ H ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) + g (x + X.X s ω - rightLimit D s ω) -
            g (riskProcess X x D s ω))
      else 0 := by 
  classical
  dsimp only
  intro hf hprod
  rw [avram_locmoll_band_atomic_integral_reindex X x q D hD ω H _ hf]
  exact tsum_congr (avram_locmoll_band_atomic_integrand_pointwise X x q D hD ω H g hg hprod)
