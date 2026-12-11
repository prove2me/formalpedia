-- Prove2me | solution 1 for Loeffen2008.Bridges.scaleHarmonicResidualUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:44:31.399336+00:00
-- url     : https://prove2.me/submissions/cff2d070-85ac-4b0b-a036-4b799cea5dfb

import Mathlib
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_9e.hex_68.Thm_AvramDividend_Classical_scaleFunction_global_continuous_of_zero_origin
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_fc.hex_31.Thm_LoeffenRenaud2010_Bridges_actual_primitive_residual_laplace
import Theorems.hex_1a.hex_7c.Thm_LoeffenRenaud2010_Bridges_right_continuous_laplace_one
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_52.hex_9e.Thm_AvramDividend_Classical_avram_p3_e_compensator_original_levy_negative_mark_sigmaFinite
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hBV : ¬ X.BoundedVariation)
    (hreg : ContDiffOn ℝ 2 W (Ioi 0)) :
    ∀ x : ℝ, 0 < x → X.generator W x - q*W x = 0 := by
  let I := LoeffenRenaud2010.integratedScale W
  let μ := X.ν.restrict (Iio (0:ℝ))
  let C := (Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ)
  let KI := SpectrallyNegativeLevy.generatorIntegrand I
  let KW := SpectrallyNegativeLevy.generatorIntegrand W
  let J := fun t => ∫ y, KI t y ∂μ
  have hW0 := Noba2018.Periodic.Bridges.unboundedActualOrigin X q hq W hW hBV
  have hWc := scaleFunction_global_continuous_of_zero_origin X q W hW hW0
  have hId (t : ℝ) : HasDerivAt I (W t) t := by
    exact intervalIntegral.integral_hasDerivAt_right (hWc.intervalIntegrable _ _)
      (hWc.stronglyMeasurableAtFilter _ _) hWc.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.mpr (fun t => (hId t).continuousAt)
  have hIdEq : deriv I = W := funext (fun t => (hId t).deriv)
  have hI2 : iteratedDeriv 2 I = deriv W := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hIdEq]
  have hneg (t : ℝ) (ht : t < 0) : I t = 0 := by
    change (∫ y in (0:ℝ)..t, W y) = 0
    rw [intervalIntegral.integral_of_ge ht.le,integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy => hW.1 y hy.2),neg_zero]
  have hC1 : ContDiffOn ℝ 1 W (Ioi 0) := hreg.of_le (by norm_num)
  have hIreg : ContDiffOn ℝ 2 I (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun z _ => (hId z).differentiableAt.differentiableWithinAt,
      fun h => by norm_num at h, hIdEq ▸ hC1⟩
  have hQ : Integrable (fun z : ℝ => min 1 (z^2)) μ := by
    refine Integrable.integrableOn (μ := X.ν) ⟨(by fun_prop), ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => le_min zero_le_one (sq_nonneg z)))).2 X.ν_integrable
  have hmI (t : ℝ) : Measurable (KI t) := by
    unfold KI SpectrallyNegativeLevy.generatorIntegrand
    have hc : MeasurableSet (Ioo (-1:ℝ) 1) := measurableSet_Ioo
    fun_prop
  have hmW (t : ℝ) : Measurable (KW t) := by
    unfold KW SpectrallyNegativeLevy.generatorIntegrand
    have hc : MeasurableSet (Ioo (-1:ℝ) 1) := measurableSet_Ioo
    fun_prop
  have hWD (t : ℝ) (ht : 0 < t) : HasDerivAt W (deriv W t) t :=
    (((hC1.differentiableOn (by norm_num)) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hJ (x : ℝ) (hx : 0 < x) : HasDerivAt J (∫ y, KW x y ∂μ) x := by
    obtain ⟨A,hA,hAB⟩ := Noba2018.Periodic.generator_integrand_negative_compact_envelope
      I hneg hIc.continuousOn x x hx le_rfl (hIreg.of_le (by norm_num)) 2 (Or.inr rfl) (fun _ => hIreg)
    have hKx : Integrable (KI x) μ := by
      apply (hQ.const_mul A).mono' (hmI x).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with y hy
      simpa only [sq_abs] using hAB x ⟨le_rfl, le_rfl⟩ y hy
    obtain ⟨B,hB,hBD⟩ := Noba2018.Periodic.generator_integrand_negative_compact_envelope
      W hW.1 hW.2.2.1 (x/2) (x+1) (by linarith) (by linarith)
      hC1 2 (Or.inr rfl) (fun _ => hreg)
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (s := Icc (x/2) (x+1))
      (bound := fun y : ℝ => B * min 1 (y^2))
      (F := KI) (F' := KW) (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall (fun t => (hmI t).aestronglyMeasurable)) hKx
      (hmW x).aestronglyMeasurable ?_ (hQ.const_mul B) ?_).2
    · filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with y hy
      intro t ht
      simpa only [sq_abs] using hBD t ht y hy
    · apply Eventually.of_forall
      intro y t ht
      have ht0 : 0 < t := (show (0:ℝ) < x/2 by linarith).trans_le ht.1
      have H := (((hId (t+y)).comp t (hasDerivAt_id t |>.add_const y)).sub (hId t)).sub
        ((hWD t ht0).mul_const (y*C y))
      simp only [KI,KW,SpectrallyNegativeLevy.generatorIntegrand,hIdEq] 
      convert H using 1
      · funext z
        simp only [Pi.sub_apply,Function.comp_apply,id,C]
        ring
      · simp only [mul_one,C]
        ring
  let R := fun t => X.generator I t - q*I t
  have hR : ∀ t > 0, R t = 1 := by
    obtain ⟨b,hb,hbAbove⟩ :=
      AvramDividend.Classical.chat04_psi_eventually_gt_of_unbounded_variation X q hq hBV
    letI : SigmaFinite X.ν :=
      AvramDividend.Classical.avram_p3_e_compensator_original_levy_negative_mark_sigmaFinite X
    apply LoeffenRenaud2010.Bridges.right_continuous_laplace_one R b hb
    · intro t ht
      have hWdc := ((hreg.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).continuousOn t ht)
        |>.continuousAt (Ioi_mem_nhds ht)
      have H : ContinuousAt (fun z => X.σ^2/2 * deriv W z + X.c * W z + J z - q * I z) t :=
        (((hWdc.const_mul _).add (hWc.continuousAt.const_mul _)).add (hJ t ht).continuousAt).sub
          (hIc.continuousAt.const_mul _)
      simpa only [R,J,KI,μ,SpectrallyNegativeLevy.generator,hI2,hIdEq] using H.continuousWithinAt
    · intro θ hθ
      exact LoeffenRenaud2010.Bridges.actual_primitive_residual_laplace X q W hW hC1
        (by rw [hW0,mul_zero]) θ (hb.trans_lt hθ) (hbAbove θ hθ.le)
  intro x hx
  have hD1 : HasDerivAt (deriv W) (iteratedDeriv 2 W x) x := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    have HR : ContDiffOn ℝ 1 (deriv W) (Ioi 0) := hreg.deriv_of_isOpen isOpen_Ioi (by norm_num)
    exact ((HR.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hConstant := (((hD1.const_mul (X.σ^2/2)).add ((hWD x hx).const_mul X.c)).add (hJ x hx)).sub
    ((hId x).const_mul q)
  have hlocal : (fun t => X.σ^2/2 * deriv W t + X.c * W t + J t - q * I t)
      =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simpa only [R,I,J,KI,μ,SpectrallyNegativeLevy.generator,hI2,hIdEq] using hR t ht
  have hfinal := (hConstant.congr_of_eventuallyEq hlocal.symm).unique (hasDerivAt_const x (1:ℝ))
  simpa only [KW,μ,SpectrallyNegativeLevy.generator] using hfinal
