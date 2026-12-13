-- Prove2me | solution 1 for RefractedLevy2010.convolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:27:11.842846+00:00
-- url     : https://prove2.me/submissions/54670bcf-11d1-4089-a083-abfcc07d5fb3

import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Theorems.hex_25.hex_6a.Thm_AvramDividend_Classical_positive_laplace_cumulative_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_60.hex_81.Thm_RefractedLevy2010_Bridges_causalConvolutionContinuous
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false


private theorem cumulativeContinuous (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, f s) (Ici 0) := by
  simpa only [mul_one] using
    RefractedLevy2010.Bridges.causalConvolutionContinuous f (fun _ => 1) hf continuousOn_const

private theorem cumulativeIntegrable (f : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hf : IntegrableOn (fun t : ℝ => Real.exp (-(θ*t))*f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => Real.exp (-(θ*t))*(∫ s in Ioc (0 : ℝ) t, f s)) (Ioi 0) := by
  have hg := (positive_laplace_constant_reference θ hθ).1
  simpa only [mul_one] using positive_causal_convolution_laplace_integrable f (fun _ => 1)
    θ hf (by simpa only [mul_one] using hg)
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 ≤ a) :
    δ * (∫ y in (0 : ℝ)..a, V (a-y)*W y) =
      (∫ y in (0 : ℝ)..a, V y) - (∫ y in (0 : ℝ)..a, W y) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  let F : ℝ → ℝ := fun x => δ * ∫ s in (0 : ℝ)..x, W s * V (x-s)
  let G : ℝ → ℝ := fun x => (∫ s in (0 : ℝ)..x, V s) - ∫ s in (0 : ℝ)..x, W s
  have hF : ContinuousOn F (Ioi 0) :=
    (continuousOn_const.mul
      (RefractedLevy2010.Bridges.causalConvolutionContinuous W V hW.2.2.1 hV.2.2.1)).mono Ioi_subset_Ici_self
  have hG : ContinuousOn G (Ioi 0) :=
    ((cumulativeContinuous V hV.2.2.1).sub (cumulativeContinuous W hW.2.2.1)).mono Ioi_subset_Ici_self
  obtain ⟨β,hβ,htail⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  have hh := continuousOn_Ioi_eq_of_laplace_eq_signed F G β hF hG ?_
  · have h := hh a (lt_of_le_of_ne ha (Ne.symm ha0))
    simpa only [F,G,mul_comm (W _) (V _)] using h
  · intro θ hθ
    have ht : 0 < θ := zero_lt_one.trans_le (hβ.trans hθ.le)
    obtain ⟨hVθ,hWθ⟩ := htail θ hθ.le
    have hw := hW.2.2.2.2 θ ht.le hWθ
    have hv := hV.2.2.2.2 θ ht.le hVθ
    have hEq (t : ℝ) : Real.exp (-θ*t) = Real.exp (-(θ*t)) := by rw [neg_mul]
    have hC := positive_causal_convolution_laplace_integrable W V θ hw.1
      (by simpa only [hEq] using hv.1)
    have hVu := cumulativeIntegrable V θ ht (by simpa only [hEq] using hv.1)
    have hWu := cumulativeIntegrable W θ ht (by simpa only [hEq] using hw.1)
    have ef : Set.EqOn (fun t => Real.exp (-θ*t)*F t)
        (fun t => δ * (Real.exp (-(θ*t)) * ∫ s in Ioc (0 : ℝ) t, W s * V (t-s))) (Ioi 0) := by
      intro t ht'
      dsimp [F]
      rw [intervalIntegral.integral_of_le (mem_Ioi.mp ht').le,hEq]
      ring
    have eg : Set.EqOn (fun t => Real.exp (-θ*t)*G t)
        (fun t => (Real.exp (-(θ*t))*(∫ s in Ioc (0 : ℝ) t, V s)) -
          (Real.exp (-(θ*t))*(∫ s in Ioc (0 : ℝ) t, W s))) (Ioi 0) := by
      intro t ht'
      simp only [G, intervalIntegral.integral_of_le (mem_Ioi.mp ht').le, hEq, mul_sub]
    refine ⟨(hC.const_mul δ).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ef.symm)),
      (hVu.sub hWu).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall eg.symm)), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi ef, setIntegral_congr_fun measurableSet_Ioi eg,
      integral_const_mul, integral_sub hVu hWu]
    rw [positive_causal_convolution_laplace_product _ _ _ hw.1 (by simpa only [hEq] using hv.1),
      positive_laplace_cumulative_real _ _ ht (by simpa only [hEq] using hv.1),
      positive_laplace_cumulative_real _ _ ht (by simpa only [hEq] using hw.1)]
    have hv' : (∫ t in Ioi (0 : ℝ), Real.exp (-(θ*t))*V t) =
        (X.ψ θ - δ*θ - q)⁻¹ := by simpa only [hEq] using hv.2
    rw [hw.2,hv']
    have hdW : X.ψ θ - q ≠ 0 := sub_ne_zero.mpr hWθ.ne'
    have hdV : X.ψ θ - δ*θ - q ≠ 0 := sub_ne_zero.mpr hVθ.ne'
    field_simp [hdW,hdV,ht.ne']
    <;> ring
