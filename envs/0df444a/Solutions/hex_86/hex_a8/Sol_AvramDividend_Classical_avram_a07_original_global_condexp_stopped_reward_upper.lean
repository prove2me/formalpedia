-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_original_global_condexp_stopped_reward_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:44:45.204703+00:00
-- url     : https://prove2.me/submissions/3b2dee30-f490-4b2d-bcd0-43c86d66198d

import Mathlib
import Theorems.hex_a7.hex_0a.Thm_AvramDividend_Classical_avram_locmoll_condition_on_initial_event
import Theorems.hex_ff.hex_b9.Thm_AvramDividend_Classical_avram_locmoll_top_original_stopped_reward_budget
import Theorems.hex_91.hex_e2.Thm_AvramDividend_Classical_avram_locmoll_cap_extension
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_66.hex_a1.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_small_band_compensated
import Definitions.hex_33.hex_b0.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_truncated_residual
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Lift the stopped infinite-cap HJB budget to the initial conditional expectation. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration
ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : ¬
X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C :
ℝ≥0∞) (hC : 0 < C) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y <
0, w y = 0) (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
(hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧
X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤
deriv w y) (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD :
IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D
ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) <
ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w
(riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (σ : Ω →
ℝ≥0) (hσstop : IsStoppingTime 𝓕.rightCont (fun ω => (σ ω : WithTop ℝ≥0))) (hσbound : ∀
ω, σ ω ≤ (n : ℝ≥0)) (hσclip : ∀ ω, σ ω ≤ (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
(F : Ω → ℝ) (hFsource : ∀ ω, F ω = Real.exp (-(q * (σ ω : ℝ))) * w (if σ ω = 0 ∨ (σ ω :
ℝ≥0∞) < ruinTime X x D ω then x + X.X (σ ω) ω - rightLimit D (σ ω) ω else riskProcess X
x D (σ ω) ω) + (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ ω : ℝ), ENNReal.ofReal
(Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal) (hFI : Integrable F P)
(hFiniteActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤) (hCtop : C = ⊤) (R : ℝ≥0 → Ω → ℝ) (hRsource :
∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun k : ℕ =>
avram_p4_h_gaussian_intrinsic_truncated_residual X k t ω) atTop (nhds (R t ω)))
(hRadapt : ∀ t : ℝ≥0, AEStronglyMeasurable[𝓕.rightCont t] (R t) P) (hRint : ∀ t : ℝ≥0,
Integrable (R t) P) (hRmart : ∀ s t : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P, condExp (𝓕.rightCont s) P
(R t) ω = R s ω) (hRbracket : ∀ t : ℝ≥0, Integrable (fun ω => (R t ω) ^ 2) P ∧ (∫ ω, (R
t ω) ^ 2 ∂P) = (t : ℝ) * X.σ ^ 2) (hJstopped : ∃ Jsmall : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, ∀ t :
ℝ≥0, Tendsto (fun k : ℕ => avram_p4_h_gaussian_intrinsic_small_band_compensated X k t
ω) atTop (nhds (Jsmall t ω))) ∧ (∀ t : ℝ≥0, Integrable (Jsmall t) P) ∧ (∀ s t : ℝ≥0, s
≤ t → ∀ᵐ ω ∂P, condExp (𝓕.rightCont s) P (Jsmall t) ω = Jsmall s ω) ∧ Integrable (fun
ω => Jsmall (σ ω) ω) P ∧ (∀ᵐ ω ∂P, condExp (𝓕.rightCont 0) P (fun ω => Jsmall (σ ω) ω)
ω = 0)) :
    ∀ᵐ ω ∂P, condExp (𝓕.rightCont 0) P F ω ≤ w x := by
  letI : IsProbabilityMeasure P := X.isProbability
  subst C
  have hsm : ContDiffOn ℝ 2 w {y : ℝ | 0 < y} := by simpa using hw_smooth
  have hgen : ∀ y : ℝ, 0 < y → X.GeneratorIntegrable w y ∧ X.generator w y-q*w y≤0 :=
    fun y hy => hw_gen y hy ENNReal.ofReal_lt_top
  have hgrad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y :=
    fun y hy => hw_grad y hy ENNReal.ofReal_lt_top
  have hσruin (ω : Ω) : (σ ω : ℝ≥0∞) ≤ ruinTime X x D ω := by
    have ht : min (ruinTime X x D ω) (n : ℝ≥0∞) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top n))
    have h := ENNReal.coe_le_coe.mpr (hσclip ω)
    rw [ENNReal.coe_toNNReal ht] at h
    exact h.trans (min_le_left _ _)
  obtain ⟨V,hVeq,hVzero,hVnonneg,hVmono,hVsec⟩ :=
    avram_locmoll_cap_extension ⊤ (by simp) w hw_cont hw0 hw_neg
      (hw_smooth.of_le (by norm_num)) hw_grad
  have hwN (y : ℝ) : 0 ≤ w y := by
    rw [← hVeq y le_top]
    exact hVnonneg y
  have hFn (ω : Ω) : 0 ≤ F ω := by
    rw [hFsource ω]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hwN _)) ENNReal.toReal_nonneg
  have hK := hwN x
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
      have hYD : IsAdmissibleLe Y x ⊤ D := by
        simpa only [IsAdmissibleLe,IsAdmissible,riskProcess,ruinTime,hYX] using hD
      have hRuin : ruinTime Y x D = ruinTime X x D := by
        funext ω
        unfold ruinTime riskProcess
        rw [hYX]
      have hRisk : riskProcess Y x D = riskProcess X x D := by
        unfold riskProcess
        rw [hYX]
      have hYGen : ∀ y : ℝ, 0 < y →
          Y.GeneratorIntegrable w y ∧ Y.generator w y-q*w y≤0 := by
        simpa only [SpectrallyNegativeLevy.GeneratorIntegrable,
          SpectrallyNegativeLevy.generator,hYν,hYσ,hYc] using hgen
      have hYjump : ∀ ω (t : ℝ≥0),
          (t = 0 ∨ (t : ℝ≥0∞) < ruinTime Y x D ω) →
          rightLimit D t ω - D t ω ≤
            w (riskProcess Y x D t ω) -
              w (riskProcess Y x D t ω - (rightLimit D t ω - D t ω)) := by
        rw [hRuin,hRisk]
        exact hjump
      have hYruin : ∀ ω, (σ ω : ℝ≥0∞) ≤ ruinTime Y x D ω := by
        rw [hRuin]
        exact hσruin
      have hb := avram_locmoll_top_original_stopped_reward_budget Y hY hYBV
        q hq w hw0 hw_cont hw_neg hsm hYGen hgrad x hx D hYD hYjump
        (n : ℝ≥0) σ hσbound hYruin hσstop
      dsimp only at hb
      rw [hRuin,hRisk,hYX] at hb
      have hQ : (∫⁻ ω, ENNReal.ofReal (F ω) ∂(ProbabilityTheory.cond P A)) ≤
          ENNReal.ofReal (w x) := by
        simp_rw [hFsource]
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
