-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_terminal_cash_condexp_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:11:03.224784+00:00
-- url     : https://prove2.me/submissions/d5ce0a79-1b58-4906-8ecd-e4c6f85623b1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a7.hex_0a.Thm_AvramDividend_Classical_avram_locmoll_condition_on_initial_event
import Theorems.hex_78.hex_e8.Thm_AvramDividend_Classical_avram_locmoll_band_terminal_cash_budget
import Theorems.hex_c7.hex_52.Thm_AvramDividend_Classical_avram_locmoll_band_clock_cash_integrable
import Theorems.hex_c3.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_clock_terminal_integrable
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Test the stopped budget against every event of the initial sigma-algebra. -/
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
    let Cash : Ω → ℝ := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    ∀ᵐ ω ∂P, condExp (𝓕.rightCont 0) P (fun η => Term η + Cash η) ω ≤
      g x + δ := by
  letI : IsProbabilityMeasure P := X.isProbability
  intro Cash Term
  let F : Ω → ℝ := fun ω => Term ω+Cash ω
  have hCashI : Integrable Cash P :=
    avram_locmoll_band_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD
      T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  have hTermI : Integrable Term P :=
    avram_locmoll_band_clock_terminal_integrable X hX hBV q hq C hC x hx hxc D hD
      T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  have hFI : Integrable F P := hTermI.add hCashI
  have hFn (ω : Ω) : 0 ≤ F ω :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (hNonneg _)) ENNReal.toReal_nonneg
  have hK : 0 ≤ g x+δ := add_nonneg (hNonneg _) hδ.le
  have hm : 𝓕.rightCont 0 ≤ mΩ := 𝓕.rightCont.le 0
  have hset (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A) :
      (∫ ω in A, F ω ∂P) ≤ ∫ _ in A, (g x+δ) ∂P := by
    by_cases hPA : P A=0
    · rw [Measure.restrict_eq_zero.mpr hPA]
      simp
    · obtain ⟨Y,hYX,hYc,hYσ,hYν,hY⟩ :=
        @avram_locmoll_condition_on_initial_event Ω mΩ P 𝓕 X hX A hA hPA
      have hYBV : ¬ Y.BoundedVariation := by
        simpa only [SpectrallyNegativeLevy.BoundedVariation,hYσ,hYν] using hBV
      have hYD : IsAdmissibleLe Y x C D := by
        simpa only [IsAdmissibleLe,IsAdmissible,riskProcess,ruinTime,hYX] using hD
      have hYprefix : ∀ ω t, t < θ ω →
          x + Y.X t ω - rightLimit D t ω ∈ Icc δ R := by
        simpa only [hYX] using hprefix
      have hYGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
          Y.GeneratorIntegrable g y ∧ Y.generator g y-q*g y≤0 := by
        simpa only [SpectrallyNegativeLevy.GeneratorIntegrable,
          SpectrallyNegativeLevy.generator,hYν,hYσ,hYc] using hGen
      have hb := avram_locmoll_band_terminal_cash_budget Y hY hYBV q hq C hC
        x hx hxc D hYD T hT δ R hδ hδx hxR θ hθle hYprefix hstop g hg hNonneg
        hZero hGrad hYGen hSec hLoss
      have hQ : (∫⁻ ω, ENNReal.ofReal (F ω) ∂(ProbabilityTheory.cond P A)) ≤
          ENNReal.ofReal (g x+δ) := by
        have hRuin : ruinTime Y x D = ruinTime X x D := by
          funext ω
          unfold ruinTime riskProcess
          rw [hYX]
        have hRisk : riskProcess Y x D = riskProcess X x D := by
          unfold riskProcess
          rw [hYX]
        dsimp only at hb
        rw [hRuin,hRisk,hYX] at hb
        exact hb
      rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul] at hQ
      have hbound := mul_le_mul_right hQ (P A)
      rw [← mul_assoc,ENNReal.mul_inv_cancel hPA (measure_ne_top P A),one_mul] at hbound
      have hfin : P A*ENNReal.ofReal (g x+δ) ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top P A) ENNReal.ofReal_ne_top
      have hreal := ENNReal.toReal_mono hfin hbound
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at hreal
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFn)
        hFI.integrableOn.aestronglyMeasurable,setIntegral_const,smul_eq_mul,measureReal_def]
      exact hreal
  let E := condExp (𝓕.rightCont 0) P F
  have hEm : StronglyMeasurable[𝓕.rightCont 0] E := stronglyMeasurable_condExp
  have hEI : Integrable E P := integrable_condExp
  have hConst : StronglyMeasurable[𝓕.rightCont 0] (fun _ : Ω => g x+δ) := stronglyMeasurable_const
  have hEt : Integrable E (P.trim hm) := hEI.trim hm hEm
  have hCt : Integrable (fun _ : Ω => g x+δ) (P.trim hm) :=
    (integrable_const _).trim hm hConst
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setIntegral_le hEt hCt
  intro A hA _
  rw [← setIntegral_trim hm hEm hA,← setIntegral_trim hm hConst hA]
  change (∫ ω in A, condExp (𝓕.rightCont 0) P F ω ∂P) ≤ _
  rw [setIntegral_condExp hm hFI hA]
  exact hset A hA
