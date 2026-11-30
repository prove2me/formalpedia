-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_original_finite_horizon_cash_condexp_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:14:06.504687+00:00
-- url     : https://prove2.me/submissions/a6755d29-c232-4b53-8818-567dbe504f55

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a7.hex_0a.Thm_AvramDividend_Classical_avram_locmoll_condition_on_initial_event
import Theorems.hex_42.hex_9e.Thm_AvramDividend_Classical_admissible_cap_truncated_ubv_stochastic_core_corrected
import Theorems.hex_e2.hex_23.Thm_AvramDividend_Classical_avram_locmoll_random_closed_cash_measurable
import Theorems.hex_c4.hex_e5.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_literal_stopped_payment_cash_lintegral_finite
import Theorems.hex_b3.hex_11.Thm_AvramDividend_Classical_avram_wave3_04_allCap_admissible_initial_capital_nonneg
import Theorems.hex_44.hex_b0.Thm_AvramDividend_Classical_avram_wave3_04_ubv_C2_gradient_secant_closed_all_caps
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Conditional A07 for arbitrary finite closed horizons. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) :
    let Cash : Ω → ℝ := fun ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
    Integrable Cash P ∧
      ∀ᵐ ω ∂P, condExp (𝓕.rightCont 0) P Cash ω ≤ w x := by

  letI : IsProbabilityMeasure P := X.isProbability
  intro Cash
  let F := Cash
  let Raw : Ω → ℝ≥0∞ := fun ω => ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
    ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)
  have hFn (ω : Ω) : 0 ≤ F ω := ENNReal.toReal_nonneg
  have hx := avram_wave3_04_allCap_admissible_initial_capital_nonneg X x C hxc D hD
  have hsec := avram_wave3_04_ubv_C2_gradient_secant_closed_all_caps
    C w hw_cont hw_smooth hw_grad 0 x le_rfl hx hxc
  have hK : 0 ≤ w x := by linarith
  have hRaw : AEMeasurable Raw P := by
    have h := avram_locmoll_random_closed_cash_measurable X x D hD.1.1 q
      (fun _ => T.toNNReal) (isStoppingTime_const 𝓕.rightCont T.toNNReal)
    simpa only [Raw,Real.coe_toNNReal _ hT] using h
  have hRawBound : (∫⁻ ω, Raw ω ∂P) ≤ ENNReal.ofReal (w x) :=
    admissible_cap_truncated_ubv_stochastic_core_corrected X hX hBV q hq w C hw0
      hw_cont hw_neg hw_smooth hw_gen hw_grad x hxc D hD hw_nonneg hjump T hT
  have hFI : Integrable F P :=
    integrable_toReal_of_lintegral_ne_top hRaw (ne_of_lt
      (hRawBound.trans_lt ENNReal.ofReal_lt_top))
  have hFof (ω : Ω) : ENNReal.ofReal (F ω) = Raw ω := by
    apply ENNReal.ofReal_toReal
    have h := avram_p4_d_dividend_original_literal_stopped_payment_cash_lintegral_finite
      D hD.1.1 ω (ruinTime X x D ω) T.toNNReal q hq.le
    exact ne_of_lt (by simpa only [Raw,Real.coe_toNNReal _ hT] using h)
  refine ⟨hFI,?_⟩
  have hm : 𝓕.rightCont 0 ≤ mΩ := 𝓕.rightCont.le 0
  have hset (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A) :
      (∫ ω in A, F ω ∂P) ≤ ∫ _ in A, w x ∂P := by
    by_cases hPA : P A=0
    · rw [Measure.restrict_eq_zero.mpr hPA]
      simp
    · obtain ⟨Y,hYX,hYc,hYσ,hYν,hY⟩ :=
        @avram_locmoll_condition_on_initial_event Ω mΩ P 𝓕 X hX A hA hPA
      have hYBV : ¬ Y.BoundedVariation := by
        simpa only [SpectrallyNegativeLevy.BoundedVariation,hYσ,hYν] using hBV
      have hYD : IsAdmissibleLe Y x C D := by
        simpa only [IsAdmissibleLe,IsAdmissible,riskProcess,ruinTime,hYX] using hD
      have hRuin : ruinTime Y x D = ruinTime X x D := by
        funext ω
        unfold ruinTime riskProcess
        rw [hYX]
      have hRisk : riskProcess Y x D = riskProcess X x D := by
        unfold riskProcess
        rw [hYX]
      have hYGen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
          Y.GeneratorIntegrable w y ∧ Y.generator w y-q*w y≤0 := by
        simpa only [SpectrallyNegativeLevy.GeneratorIntegrable,
          SpectrallyNegativeLevy.generator,hYν,hYσ,hYc] using hw_gen
      have hYnonneg : ∀ ω (t : ℝ≥0), 0 < t →
          (t : ℝ≥0∞) < ruinTime Y x D ω → 0 ≤ w (riskProcess Y x D t ω) := by
        rw [hRuin,hRisk]
        exact hw_nonneg
      have hYjump : ∀ ω (t : ℝ≥0),
          (t = 0 ∨ (t : ℝ≥0∞) < ruinTime Y x D ω) →
          rightLimit D t ω - D t ω ≤
            w (riskProcess Y x D t ω) -
              w (riskProcess Y x D t ω - (rightLimit D t ω - D t ω)) := by
        rw [hRuin,hRisk]
        exact hjump
      have hb := admissible_cap_truncated_ubv_stochastic_core_corrected Y hY hYBV
        q hq w C hw0 hw_cont hw_neg hw_smooth hYGen hw_grad x hxc D hYD
        hYnonneg hYjump T hT
      rw [hRuin] at hb
      have hQ : (∫⁻ ω, ENNReal.ofReal (F ω) ∂(ProbabilityTheory.cond P A)) ≤
          ENNReal.ofReal (w x) := by
        simp_rw [hFof]
        exact hb
      rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul] at hQ
      have hbound := mul_le_mul_right hQ (P A)
      rw [← mul_assoc,ENNReal.mul_inv_cancel hPA (measure_ne_top P A),one_mul] at hbound
      have hfin : P A*ENNReal.ofReal (w x) ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top P A) ENNReal.ofReal_ne_top
      have hreal := ENNReal.toReal_mono hfin hbound
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at hreal
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFn)
        hFI.integrableOn.aestronglyMeasurable,setIntegral_const,smul_eq_mul,measureReal_def]
      exact hreal
  let E := condExp (𝓕.rightCont 0) P F
  have hEm : StronglyMeasurable[𝓕.rightCont 0] E := stronglyMeasurable_condExp
  have hEI : Integrable E P := integrable_condExp
  have hConst : StronglyMeasurable[𝓕.rightCont 0] (fun _ : Ω => w x) := stronglyMeasurable_const
  have hEt : Integrable E (P.trim hm) := hEI.trim hm hEm
  have hCt : Integrable (fun _ : Ω => w x) (P.trim hm) :=
    (integrable_const _).trim hm hConst
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setIntegral_le hEt hCt
  intro A hA _
  rw [← setIntegral_trim hm hEm hA,← setIntegral_trim hm hConst hA]
  change (∫ ω in A, condExp (𝓕.rightCont 0) P F ω ∂P) ≤ _
  rw [setIntegral_condExp hm hFI hA]
  exact hset A hA
