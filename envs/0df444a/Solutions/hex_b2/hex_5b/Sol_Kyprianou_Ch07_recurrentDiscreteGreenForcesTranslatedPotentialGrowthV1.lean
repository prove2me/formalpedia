-- Prove2me | solution 1 for Kyprianou.Ch07.recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:21:13.725446+00:00
-- url     : https://prove2.me/submissions/628af645-0faf-4612-922c-8ef235b5e909

import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Theorems.hex_13.hex_25.Thm_Kyprianou_Ch07_realWalkCharacteristicQuadraticLowerBoundV1
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_d0.hex_af.Thm_Kyprianou_Ch07_recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (hn : M ≠ Measure.dirac 0)
    (hf : ¬ ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) < ⊤)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ θ ∈ Ioo (-δ) δ, θ ≠ 0 → charFun M θ ≠ 1)
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hr' : Tendsto r atTop (𝓝 1)) :
    ∀ C : ℝ, ∃ y : ℝ, ∀ᶠ n in atTop, C <
      ∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*y))*((1-(r n:ℂ)*charFun M θ)⁻¹).re := by
  have cosineCompensatedBoundsForceIntegrabilityV1
      (R : ℝ → ℝ) (hR : Measurable R) (hpos : ∀ θ, 0 ≤ R θ)
      (δ : ℝ) (hδ : δ ≤ Real.pi) (C : ℝ)
      (hI : ∀ j : ℕ, IntegrableOn (fun θ => (1-Real.cos (θ*(j:ℝ)))*R θ) (Ioo (-δ) δ) volume)
      (hC : ∀ j : ℕ, (∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*(j:ℝ)))*R θ) ≤ C) :
      IntegrableOn R (Ioo (-δ) δ) volume := by
    have complexGeometricCesaroVanishesV1 (z : ℂ) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
        Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, z^j)/(n:ℂ)) atTop (𝓝 0) := by
      have hnorm (n : ℕ) :
          ‖(∑ j ∈ Finset.range n, z^j)/(n:ℂ)‖ ≤ (2/‖z-1‖) * ((n:ℝ)⁻¹) := by
        have he := geom_sum_eq hne n
        rw [he,norm_div,norm_div,Complex.norm_natCast,← div_eq_mul_inv]
        have hzd : ‖z^n-1‖ ≤ 2 := by
          calc
            _ ≤ ‖z^n‖+‖(1:ℂ)‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_pow,norm_one]; linarith [pow_le_one₀ (norm_nonneg z) hz (n := n)]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hzd (norm_nonneg _)) (Nat.cast_nonneg _)
      have hlim : Tendsto (fun n : ℕ => (2/‖z-1‖) * ((n:ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa only [mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2/‖z-1‖)
      exact squeeze_zero_norm hnorm hlim
    have cosineCesaroVanishesOnPuncturedWindowV1 (θ : ℝ) (hθ : |θ| < Real.pi)
        (hne : θ ≠ 0) :
        Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, Real.cos (θ*(j:ℝ)))/(n:ℝ))
          atTop (𝓝 0) := by
      let z := Complex.exp ((θ:ℂ)*Complex.I)
      have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
      have hne' : z ≠ 1 := by
        intro he
        have h := congrArg Complex.re he
        have hcos : Real.cos θ = 1 := by simpa [z,Complex.exp_re] using h
        have hb := Real.cos_le_one_sub_mul_cos_sq hθ.le
        have hp : 0 < 2 / Real.pi^2 * θ^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hne)
        linarith
      have h := Complex.continuous_re.continuousAt.tendsto.comp
        (complexGeometricCesaroVanishesV1 z hz.le hne')
      have he (n : ℕ) :
          (((∑ j ∈ Finset.range n, z^j)/(n:ℂ)).re) =
          (∑ j ∈ Finset.range n, Real.cos (θ*(j:ℝ)))/(n:ℝ) := by
        rw [show (n:ℂ) = ((n:ℝ):ℂ) by norm_cast,div_eq_mul_inv, ← Complex.ofReal_inv]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.re_sum,
          ← div_eq_mul_inv]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [show z^j = Complex.exp (((θ*(j:ℝ):ℝ):ℂ)*Complex.I) by
          dsimp only [z]; rw [← Complex.exp_nat_mul]; push_cast; ring]
        simp [Complex.exp_re]
      simpa only [Function.comp_def,he,Complex.zero_re] using h
    let μ := (volume : Measure ℝ).restrict (Ioo (-δ) δ)
    let f (j : ℕ) (θ : ℝ) := (1-Real.cos (θ*(j:ℝ)))*R θ
    let F (n : ℕ) (θ : ℝ) := (↑(n+1):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), f j θ
    have hf (j : ℕ) : Measurable (f j) :=
      (measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_id.mul_const _))).mul hR
    have hF (n : ℕ) : Measurable (F n) := by
      dsimp only [F]
      exact (Finset.measurable_sum _ fun j _ => hf j).const_mul _
    have hF0 (n : ℕ) (θ : ℝ) : 0 ≤ F n θ := by
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hpos _)
    have hFI (n : ℕ) : Integrable (F n) μ := by
      dsimp only [F]
      exact (integrable_finset_sum _ fun j _ => hI j).const_mul _
    have hFC (n : ℕ) : (∫ θ, F n θ ∂μ) ≤ C := by
      dsimp only [F]
      rw [integral_const_mul,integral_finset_sum _ (fun j _ => hI j)]
      calc
        _ ≤ (↑(n+1):ℝ)⁻¹ * ∑ _j ∈ Finset.range (n+1), C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hC j) (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = C := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          have hne : (↑(n+1):ℝ) ≠ 0 := by positivity
          exact inv_mul_cancel_left₀ hne C
    have hFconv : ∀ᵐ θ ∂μ, Tendsto (fun n => F n θ) atTop (𝓝 (R θ)) := by
      have ha : ∀ᵐ θ ∂μ, θ ∈ Ioo (-δ) δ := ae_restrict_mem measurableSet_Ioo
      have hz : ∀ᵐ θ ∂μ, θ ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ha,hz] with θ hθ hθ0
      have ht := (cosineCesaroVanishesOnPuncturedWindowV1 θ ((abs_lt.mpr hθ).trans_le hδ) hθ0).comp
        (tendsto_add_atTop_nat 1)
      have he (n : ℕ) :
          F n θ = (1-(∑ j ∈ Finset.range (n+1), Real.cos (θ*(j:ℝ)))/(↑(n+1):ℝ))*R θ := by
        dsimp only [F,f]
        rw [← Finset.sum_mul,Finset.sum_sub_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
        field_simp
      simp only [he]
      simpa only [sub_zero,one_mul,Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (R θ)
    refine ⟨hR.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hpos)).mpr ?_⟩
    have hMass (n : ℕ) : (∫⁻ θ, ENNReal.ofReal (F n θ) ∂μ) ≤ ENNReal.ofReal C := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hF0 n))]
      exact ENNReal.ofReal_le_ofReal (hFC n)
    calc
      _ = ∫⁻ θ, liminf (fun n => ENNReal.ofReal (F n θ)) atTop ∂μ := lintegral_congr_ae
        (hFconv.mono fun _ h => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ θ, ENNReal.ofReal (F n θ) ∂μ) atTop :=
        lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hF n))
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal C) atTop := liminf_le_liminf (Eventually.of_forall hMass)
      _ = ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have quadraticGapControlsCompensatedAbelResolventV1 (z : ℂ) (c θ y r : ℝ)
      (hc : 0 < c) (hr : 1/2 ≤ r) (hr1 : r ≤ 1) (hgap : c*θ^2 ≤ 1-z.re) :
      |(1-Real.cos (θ*y))*((1-(r:ℂ)*z)⁻¹).re| ≤ y^2/c := by
    have hsafe : 0 ≤ 1-Real.cos (θ*y) := sub_nonneg.mpr (Real.cos_le_one _)
    by_cases hθ : θ = 0
    · subst θ; simp [div_nonneg (sq_nonneg _) hc.le]
    have hsq : 0 < θ^2 := sq_pos_of_ne_zero hθ
    have hden : (c*θ^2)/2 ≤ (1-(r:ℂ)*z).re := by
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ r by linarith)
      have h2 := mul_le_mul_of_nonneg_right hr (mul_nonneg hc.le hsq.le)
      linarith
    have hd : (c*θ^2)/2 ≤ ‖1-(r:ℂ)*z‖ := hden.trans (Complex.re_le_norm _)
    have hdpos : 0 < c*θ^2/2 := by positivity
    have hbound : |((1-(r:ℂ)*z)⁻¹).re| ≤ (c*θ^2/2)⁻¹ := by
      calc
        _ ≤ ‖(1-(r:ℂ)*z)⁻¹‖ := Complex.abs_re_le_norm _
        _ = _ := norm_inv _
        _ ≤ _ := inv_anti₀ hdpos hd
    have hcos : 1-Real.cos (θ*y) ≤ (θ*y)^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ*y)]
    rw [abs_mul,abs_of_nonneg hsafe]
    calc
      _ ≤ ((θ*y)^2/2)*(c*θ^2/2)⁻¹ := mul_le_mul hcos hbound (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hc.ne',hθ] <;> ring
  have realWalkCompensatedAbelLimitV1 (M : Measure ℝ) [IsProbabilityMeasure M]
      (ε c : ℝ) (hc : 0 < c) (hgap : ∀ θ, |θ| < ε → c*θ^2 ≤ 1-(charFun M θ).re)
      (δ y : ℝ) (hδε : δ ≤ ε) (r : ℕ → ℝ)
      (hr : ∀ n, 1/2 ≤ r n ∧ r n ≤ 1) (hrt : Tendsto r atTop (𝓝 1)) :
      Tendsto (fun n => ∫ θ in Ioo (-δ) δ,
        (1-Real.cos (θ*y))*((1-(r n:ℂ)*charFun M θ)⁻¹).re)
        atTop (𝓝 (∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*y))*((1-charFun M θ)⁻¹).re)) := by
    let S := Ioo (-δ) δ
    let μ := (volume : Measure ℝ).restrict S
    have hS : ∀ᵐ θ ∂μ, θ ∈ S := ae_restrict_mem measurableSet_Ioo
    have hz : ∀ᵐ θ ∂μ, θ ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hm : Measurable (fun θ : ℝ => 1-Real.cos (θ*y)) :=
      measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_id.mul_const y))
    apply tendsto_integral_of_dominated_convergence (fun _ => y^2/c)
    · intro n
      exact (hm.mul (Complex.continuous_re.measurable.comp
        ((measurable_const.sub (measurable_const.mul measurable_charFun)).inv))).aestronglyMeasurable
    · exact integrableOn_const (by simp [S,Real.volume_Ioo])
    · intro n
      filter_upwards [hS] with θ hθ
      exact quadraticGapControlsCompensatedAbelResolventV1 _ _ _ _ _ hc (hr n).1 (hr n).2
        (hgap _ ((abs_lt.mpr hθ).trans_le hδε))
    · filter_upwards [hS,hz] with θ hθ h0
      have hg := hgap _ ((abs_lt.mpr hθ).trans_le hδε)
      have hden : (1:ℂ)-charFun M θ ≠ 0 := by
        intro he
        have he' := congrArg Complex.re he
        simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at he'
        have hp : 0 < c*θ^2 := mul_pos hc (sq_pos_of_ne_zero h0)
        linarith
      have hp : Tendsto (fun n => (1:ℂ)-(r n:ℂ)*charFun M θ) atTop (𝓝 (1-charFun M θ)) := by
        simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrt).mul_const (charFun M θ))
      exact tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hp.inv₀ hden))
  obtain ⟨ε,c,hε,hc,hQ⟩ := Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1 M hn
  let ρ := min δ (min ε Real.pi)
  have hρ : 0 < ρ := lt_min hδ (lt_min hε Real.pi_pos)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hρπ : ρ ≤ Real.pi := (min_le_right _ _).trans (min_le_right _ _)
  let R (θ : ℝ) := ((1-charFun M θ)⁻¹).re
  have hMR : Measurable R :=
    Complex.continuous_re.measurable.comp ((measurable_const.sub measurable_charFun).inv)
  have hpR (θ : ℝ) : 0 ≤ R θ := by
    dsimp [R]; rw [Complex.inv_re,Complex.sub_re,Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one θ)))
      (Complex.normSq_nonneg _)
  have hI (j : ℕ) :
      IntegrableOn (fun θ => (1-Real.cos (θ*(j:ℝ)))*R θ) (Ioo (-ρ) ρ) volume := by
    apply (integrableOn_const (C := (j:ℝ)^2/c) (by simp [Real.volume_Ioo])).mono'
    · exact ((measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_id.mul_const _))).mul hMR).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -ρ) (b := ρ))] with θ hθ
      rw [Real.norm_eq_abs]
      simpa only [Complex.ofReal_one,one_mul] using
        quadraticGapControlsCompensatedAbelResolventV1 (charFun M θ) c θ (j:ℝ) 1 hc
          (by norm_num) le_rfl (hQ θ ((abs_lt.mpr hθ).trans_le hρε))
  intro C
  obtain ⟨j,hj⟩ : ∃ j : ℕ, C < ∫ θ in Ioo (-ρ) ρ, (1-Real.cos (θ*(j:ℝ)))*R θ := by
    by_contra! h
    exact Kyprianou.Ch07.recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1 M hn hf ρ hρ
      (cosineCompensatedBoundsForceIntegrabilityV1 R hMR hpR ρ hρπ C hI h)
  refine ⟨(j:ℝ),?_⟩
  have hlim := realWalkCompensatedAbelLimitV1 M ε c hc hQ ρ (j:ℝ) hρε r
    (fun n => ⟨(hr n).1,(hr n).2.le⟩) hr'
  filter_upwards [hlim.eventually (eventually_gt_nhds hj)] with n hn
  refine hn.trans_le ?_
  let z (θ : ℝ) := (1-Real.cos (θ*(j:ℝ)))*((1-(r n:ℂ)*charFun M θ)⁻¹).re
  have hn0 : 0 ≤ r n := by linarith [(hr n).1]
  have hRe (θ : ℝ) : 1-r n ≤ (1-(r n:ℂ)*charFun M θ).re := by
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hh := mul_le_mul_of_nonneg_left ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one θ)) hn0
    linarith
  have hz : Continuous z := by
    apply (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul_const _))).mul
    apply Complex.continuous_re.comp
    apply (continuous_const.sub (continuous_const.mul continuous_charFun)).inv₀
    intro θ he
    have h := hRe θ
    change (1:ℂ)-(r n:ℂ)*charFun M θ = 0 at he
    rw [he,Complex.zero_re] at h
    linarith [(hr n).2]
  have hz0 (θ : ℝ) : 0 ≤ z θ := by
    dsimp [z]
    rw [Complex.inv_re]
    exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (div_nonneg ((sub_nonneg.mpr (hr n).2.le).trans (hRe θ)) (Complex.normSq_nonneg _))
  have hS : Ioo (-ρ) ρ ⊆ Ioo (-δ) δ := by
    intro θ hθ
    exact abs_lt.mp ((abs_lt.mpr hθ).trans_le hρδ)
  have hi : IntegrableOn z (Ioo (-δ) δ) volume :=
    (hz.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact setIntegral_mono_set hi (Eventually.of_forall hz0) hS.eventuallyLE
