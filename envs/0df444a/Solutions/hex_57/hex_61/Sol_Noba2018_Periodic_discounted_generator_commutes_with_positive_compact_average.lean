-- Prove2me | solution 1 for Noba2018.Periodic.discounted_generator_commutes_with_positive_compact_average
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:40:49.506604+00:00
-- url     : https://prove2.me/submissions/64603d72-205d-4f50-b390-1c3057d525af

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_f6.hex_36.Thm_Noba2018_Periodic_averaged_generator_jump_integrable_on_product
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
import Theorems.hex_80.hex_57.Thm_Noba2018_Periodic_second_deriv_positive_compact_average
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- Translated bounded-continuous-halfline, zero-negative test values are
integrable against every compactly supported finite shift law. -/
private theorem integrable_shifted_of_zero_negative
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let R := max 0 (x+b)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable) B
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hB _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hZero _ (lt_of_not_ge h),hB0]

/-- A positive translation of a compactly supported probability sees only
the continuous part of the test; no regularity is asked outside (0,∞). -/
private theorem integrable_shifted_of_positive_compact_support
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let g := (Ioi (0 : ℝ)).piecewise f (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  have he : (fun s => f (x+s)) =ᵐ[μ] (fun s => g (x+s)) := by
    filter_upwards [hμ] with s hs
    have H : 0 < x+s := hx.trans_le (add_le_add_right hs.1 x)
    simp [g,H]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Icc (x+a) (x+b) ⊆ Ioi (0 : ℝ) from fun s hs => hx.trans_le hs.1))
  apply Integrable.of_bound ((hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable.congr he.symm) C
  filter_upwards [hμ] with s hs
  exact hC _ ⟨add_le_add_right hs.1 x,add_le_add_right hs.2 x⟩

/-- Fubini exchange for the jump portion of the one-sided averaged Lévy
generator. The substantive domination premise is joint integrability of
the actual jump residual over the shift law and negative jump measure. -/
private theorem jump_generator_integrable_and_commutes_with_average
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite (ν.restrict (Iio (0 : ℝ)))]
    (f g : ℝ → ℝ) (x : ℝ) (hg : ∀ y, g y = ∫ s, f (y+s) ∂μ)
    (hd : deriv g x = ∫ s, deriv f (x+s) ∂μ)
    (hfi : ∀ y, Integrable (fun s => f (y+s)) μ)
    (hdi : Integrable (fun s => deriv f (x+s)) μ)
    (hJ : Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2)
      (μ.prod (ν.restrict (Iio (0 : ℝ))))) :
    IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand g x) (Iio (0 : ℝ)) ν ∧
    (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g x z ∂ν) =
      ∫ s, ∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f (x+s) z ∂ν ∂μ := by
  let J := fun s z => SpectrallyNegativeLevy.generatorIntegrand f (x+s) z
  have he (z : ℝ) :
      SpectrallyNegativeLevy.generatorIntegrand g x z = ∫ s, J s z ∂μ := by
    let B := z * (Ioo (-1 : ℝ) 1).indicator 1 z
    have H (s : ℝ) : J s z = f (x+z+s)-f (x+s)-deriv f (x+s)*B := by
      unfold J SpectrallyNegativeLevy.generatorIntegrand B
      ring_nf
    have hs :
        (∫ s, f (x+z+s)-f (x+s)-deriv f (x+s)*B ∂μ) =
          ((∫ s, f (x+z+s) ∂μ)-(∫ s, f (x+s) ∂μ)) -
            (∫ s, deriv f (x+s) ∂μ)*B := by
      have hh := integral_sub ((hfi (x+z)).sub (hfi x)) (hdi.mul_const B)
      simpa only [Pi.sub_apply,integral_sub (hfi (x+z)) (hfi x),integral_mul_const] using hh
    simp_rw [H,hs]
    unfold SpectrallyNegativeLevy.generatorIntegrand B
    rw [hg (x+z),hg x,hd]
    ring
  constructor
  · have H := hJ.integral_prod_right
    change Integrable (fun z => ∫ s, J s z ∂μ) (ν.restrict (Iio (0 : ℝ))) at H
    exact H.congr (ae_of_all _ fun z => (he z).symm)
  · simp_rw [he]
    exact (integral_integral_swap (f := J) hJ).symm

/-- Analytic one-sided generator commutation. The original C¹ BV or C² UBV
hypothesis is enough; no smoothness at the zero boundary is needed. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x q : ℝ)
    (hab : a ≤ b) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f)
    (g : ℝ → ℝ) (hg : ∀ y, g y = ∫ s, f (y+s) ∂μ) :
    L.GeneratorIntegrable g x ∧ Integrable (fun s => discountedGenerator L q f (x+s)) μ ∧
      discountedGenerator L q g x = ∫ s, discountedGenerator L q f (x+s) ∂μ := by
  let ν := L.ν.restrict (Iio (0 : ℝ))
  haveI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  haveI : SFinite ν := by unfold ν; infer_instance
  let J := fun p : ℝ × ℝ => SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2
  have hJ : Integrable J (μ.prod ν) :=
    averaged_generator_jump_integrable_on_product L μ a b x hab hμ hx f hf hZero hCont hSmooth
  have hfi (y : ℝ) : Integrable (fun s => f (y+s)) μ :=
    integrable_shifted_of_zero_negative μ a b y hμ f hf hZero hCont
  have hC1 : ContDiffOn ℝ 1 f (Ioi 0) := by
    by_cases h : L.BoundedVariation
    · exact hSmooth.1 h
    · exact (hSmooth.2 h).of_le (by norm_num)
  have he : g = fun y => ∫ s, f (y+s) ∂μ := funext hg
  have hd : deriv g x = ∫ s, deriv f (x+s) ∂μ := by
    rw [he]
    exact deriv_positive_compact_average μ a b x hμ hx f hC1
  have hdi := integrable_shifted_of_positive_compact_support μ a b x hμ hx
    (deriv f) (hC1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
  obtain ⟨hJg,hJe⟩ := jump_generator_integrable_and_commutes_with_average
    μ L.ν f g x hg hd hfi hdi hJ
  let G := fun (w : ℝ → ℝ) (s : ℝ) => L.σ^2/2 * iteratedDeriv 2 w s
  have hG : Integrable (fun s => G f (x+s)) μ ∧ G g x = ∫ s, G f (x+s) ∂μ := by
    by_cases h : L.BoundedVariation
    · simp [G,h.1]
    · have hC2 := hSmooth.2 h
      have hdd := second_deriv_positive_compact_average μ a b x hμ hx f hC2
      have hdc : ContinuousOn (iteratedDeriv 2 f) (Ioi 0) := by
        have hdc := ((hC2.deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
        simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero] using hdc
      refine ⟨(integrable_shifted_of_positive_compact_support μ a b x hμ hx _ hdc).const_mul _,?_⟩
      simp only [G, integral_const_mul, he,hdd]
  let F := fun s => q*f (x+s)
  let A := fun s => L.c*deriv f (x+s)
  let K := fun s => ∫ z, J (s,z) ∂ν
  have hA : Integrable A μ := hdi.const_mul _
  have hF : Integrable F μ := (hfi x).const_mul _
  have hK : Integrable K μ := hJ.integral_prod_left
  have hfΓ : Integrable (fun s => discountedGenerator L q f (x+s)) μ :=
    ((hG.1.add hA).add hK).sub hF
  refine ⟨hJg,hfΓ,?_⟩
  change G g x + L.c*deriv g x +
      (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g x z ∂L.ν) - q*g x =
    (∫ s, G f (x+s)+A s+K s-F s ∂μ)
  have hsplit : (∫ s, G f (x+s)+A s+K s-F s ∂μ) =
      (∫ s, G f (x+s) ∂μ)+(∫ s, A s ∂μ)+(∫ s, K s ∂μ)-(∫ s, F s ∂μ) := by
    have H₁ : (∫ s, G f (x+s)+A s+K s ∂μ) =
        (∫ s, G f (x+s)+A s ∂μ)+(∫ s, K s ∂μ) := by
      simpa only [Pi.add_apply] using (integral_add (hG.1.add hA) hK)
    have H₂ := integral_add hG.1 hA
    have H₃ : (∫ s, G f (x+s)+A s+K s-F s ∂μ) =
        (∫ s, G f (x+s)+A s+K s ∂μ)-(∫ s, F s ∂μ) := by
      simpa only [Pi.add_apply] using integral_sub ((hG.1.add hA).add hK) hF
    rw [H₃,H₁,H₂]
  rw [hsplit,hG.2,hd,hJe,hg x]
  simp [A,F,K,J,ν,integral_const_mul]
