-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_source_pathwise_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:56:23.615977+00:00
-- url     : https://prove2.me/submissions/2d04414f-2401-4cd3-84f7-bc00ecb4a8a4

import Mathlib
import Theorems.hex_cd.hex_18.Thm_AvramDividend_Classical_avram_locmoll_band_source_limit_of_dividend
import Theorems.hex_5d.hex_5b.Thm_AvramDividend_Classical_avram_locmoll_band_grid_dividend_limit
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_d5.hex_ee.Thm_AvramDividend_Classical_avram_locmoll_band_clock_le_ruin
import Theorems.hex_e9.hex_2e.Thm_AvramDividend_Classical_avram_wave6_06_actual_ruin_stopped_random_grid_four_event_endpoint
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    ∀ᵐ ω ∂P, Tendsto (fun n => Source n ω) atTop (𝓝 (L ω)) := by 
  dsimp only
  have hd := avram_locmoll_band_grid_dividend_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss m hm
  obtain ⟨hmono,hzero,hend⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  have hRuin := avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix
  filter_upwards [hd] with ω hdiv
  apply avram_locmoll_band_source_limit_of_dividend _ _ _ _ _ _ ?_ hdiv.2
  apply Filter.Eventually.of_forall
  intro n
  have hc : θ ω ≤ (fun i : ℕ => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (m n+1) := by
    rw [show (fun i : ℕ => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (m n+1) =
      T.toNNReal from hend n]
    exact hθle ω
  have he := avram_wave6_06_actual_ruin_stopped_random_grid_four_event_endpoint
    X x q D hD.1.1 g ω θ (hRuin ω) _ (hmono n) (hzero n) (m n+1) hc
  dsimp only at he ⊢
  linarith only [he]
