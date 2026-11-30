-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_source_L_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:05:15.977205+00:00
-- url     : https://prove2.me/submissions/36109ba4-4823-423f-8aa6-12f9bda1fad8

import Mathlib
import Theorems.hex_7e.hex_06.Thm_AvramDividend_Classical_avram_locmoll_band_source_pathwise_limit
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_2e.hex_d6.Thm_AvramDividend_Classical_avram_gledger74_measurable_original_clipped_NNReal_clock_to_real
import Theorems.hex_c7.hex_52.Thm_AvramDividend_Classical_avram_locmoll_band_clock_cash_integrable
import Theorems.hex_c3.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_clock_terminal_integrable
import Theorems.hex_9d.hex_ab.Thm_AvramDividend_Classical_avram_locmoll_band_signed_secant_cash_bound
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
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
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
    Integrable L P := by 
  intro Cash G Term J Diff L
  have hpath := avram_locmoll_band_source_pathwise_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss id tendsto_id
  let v : ℕ → ℕ → Ω → ℝ≥0 := fun n i ω => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)) (θ ω)
  let E : ℕ → ℕ → Ω → ℝ := fun n i ω => Real.exp (-(q * (v n i ω : ℝ)))
  let Y : ℕ → ℕ → Ω → ℝ := fun n i ω => x + X.X (v n i ω) ω - rightLimit D (v n i ω) ω
  let Z : ℕ → ℕ → Ω → ℝ := fun n i ω => x + X.X (v n (i+1) ω) ω - rightLimit D (v n i ω) ω
  let S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    ((E n (i+1) ω - E n i ω) * g (Y n i ω) +
      E n (i+1) ω * (g (Z n i ω) - g (Y n i ω)))
  have hθtop : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hobs (n i : ℕ) : Measurable (fun ω => X.X (v n i ω) ω) ∧
      Measurable (fun ω => rightLimit D (v n i ω) ω) := by
    simpa only [v,mul_div_assoc] using avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
      X hX D hD.1.1 θ hstop (T.toNNReal / ((n : ℝ≥0)+1)) i
  have hE (n i : ℕ) : Measurable (E n i) :=
    Real.measurable_exp.comp ((measurable_const.mul
      (avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hθtop _)).neg)
  have hY (n i : ℕ) : Measurable (Y n i) := (measurable_const.add (hobs n i).1).sub (hobs n i).2
  have hZ (n i : ℕ) : Measurable (Z n i) := (measurable_const.add (hobs n (i+1)).1).sub (hobs n i).2
  have hS : ∀ n, AEStronglyMeasurable (S n) P := by
    intro n
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ =>
      (((hE n (i+1)).sub (hE n i)).mul (hg.continuous.measurable.comp (hY n i))).add
      ((hE n (i+1)).mul ((hg.continuous.measurable.comp (hZ n i)).sub (hg.continuous.measurable.comp (hY n i)))))
  have hLm : AEStronglyMeasurable L P := aestronglyMeasurable_of_tendsto_ae atTop hS hpath
  have hCash : Integrable Cash P := avram_locmoll_band_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  have hTerm : Integrable Term P := avram_locmoll_band_clock_terminal_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨K,hK,hbound⟩ := avram_locmoll_band_signed_secant_cash_bound X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  let H : Ω → ℝ := fun ω => Diff ω + ∑' s : ℝ≥0, J ω s
  have hHm : AEStronglyMeasurable H P := by
    have hm := ((hTerm.aestronglyMeasurable.add hCash.aestronglyMeasurable).sub
      (aestronglyMeasurable_const (b := g x))).sub hLm
    apply hm.congr
    apply Filter.Eventually.of_forall
    intro ω
    dsimp [L,H]
    ring
  have hH : Integrable H P := (hCash.const_mul K).mono' hHm (Filter.Eventually.of_forall hbound)
  exact ((hTerm.add hCash).sub (integrable_const (g x))).sub hH
