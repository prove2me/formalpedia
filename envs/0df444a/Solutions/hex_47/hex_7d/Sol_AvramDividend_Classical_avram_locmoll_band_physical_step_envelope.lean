-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_physical_step_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:37:06.752839+00:00
-- url     : https://prove2.me/submissions/3d6e25a4-14a1-4b93-bdcc-3acb1aa2d3cd

import Mathlib
import Theorems.hex_77.hex_a1.Thm_AvramDividend_Classical_avram_locmoll_band_physical_step_bounds
import Theorems.hex_0e.hex_81.Thm_AvramDividend_Classical_avram_locmoll_band_generic_secant_envelope
import Theorems.hex_d2.hex_02.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_finite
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
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
    let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n)) →
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = Real.exp (-(q * (r : ℝ))))) →
    ∃ K : ℝ, (∀ᵐ t ∂μ, B t ≤ A t ∧ ∀ n, b n t ≤ a n t) ∧
      (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ => K) μ ∧
      (∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ K) := by 
  dsimp only
  intro hmF hcell
  obtain ⟨L,horder,hdom⟩ := avram_locmoll_band_physical_step_bounds X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss m hm ω a b c hcell
  let μ := (dividendMeasure D ω).restrict (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD.1.1 ω (θ ω)
  have hE : Measurable (fun t : ℝ => Real.exp (-(q * t))) := by fun_prop
  obtain ⟨K,hF,hK,hbound⟩ := avram_locmoll_band_generic_secant_envelope μ g hg a b c _ L hmF hE hdom
  exact ⟨K,horder,hF,hK,hbound⟩
