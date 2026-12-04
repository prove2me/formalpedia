-- Prove2me | solution 1 for FiniteEnergyPlane.setIntegral_halfAnnulus_eq_integral_circleMap
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T11:59:17.037244+00:00
-- url     : https://prove2.me/submissions/f56a0e66-c5fa-4473-a9fb-3ffac9c812f4

import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod



namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

theorem setIntegral_halfAnnulus_eq_integral_circleMap_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ → F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im}) :
    ∫ z in {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im}, f z =
      ∫ r in a..b, r • ∫ θ in 0..π, f (circleMap 0 r θ) := by
  set A : Set ℂ := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im} with hAdef
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter
        (measurableSet_lt measurable_const Complex.measurable_im))
  have hpol : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, zero_add,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hmemA : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (-π) π →
      (circleMap 0 r θ ∈ A ↔ r ∈ Ico a b ∧ θ ∈ Ioo 0 π) := by
    intro r θ hr hθ
    simp only [hAdef, mem_setOf_eq, norm_circleMap_zero, abs_of_pos hr, circleMap_zero_im,
      mem_Ico, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_, hθ.2⟩
      by_contra h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hθ.1.le
      nlinarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h2, mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h3 h4)⟩
  set S : Set (ℝ × ℝ) := Ico a b ×ˢ Ioo 0 π with hS
  set H : ℝ × ℝ → F := S.indicator (fun p => p.1 • f (circleMap 0 p.1 p.2)) with hH
  have hcm : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap; fun_prop
  have hHi : Integrable H := by
    rw [hH, integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ioo)]
    have hK : IsCompact (Icc a b ×ˢ Icc 0 π) := isCompact_Icc.prod isCompact_Icc
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 • f (circleMap 0 p.1 p.2))
        (Icc a b ×ˢ Icc 0 π) := by
      refine continuousOn_fst.smul (hf.comp hcm.continuousOn ?_)
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
      refine ⟨?_, ?_, ?_⟩
      · simp only [norm_circleMap_zero, abs_of_pos hr0]; exact hr.1
      · simp only [norm_circleMap_zero, abs_of_pos hr0]; exact hr.2
      · simp only [circleMap_zero_im]
        exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    exact (hc.integrableOn_compact hK).mono_set
      (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
  have h1 : ∫ z in A, f z = ∫ p in polarCoord.target, p.1 • A.indicator f
      (Complex.polarCoord.symm p) := by
    rw [← integral_indicator hA, Complex.integral_comp_polarCoord_symm]
  have h2 : ∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p) =
      ∫ p in polarCoord.target, H p := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet (fun p hp => ?_)
    obtain ⟨r, θ⟩ := p
    have hr : 0 < r := hp.1
    have hθ : θ ∈ Ioo (-π) π := hp.2
    rw [hpol]
    simp only [hH, hS, indicator, mem_prod, hmemA r θ hr hθ]
    by_cases h : r ∈ Ico a b ∧ θ ∈ Ioo 0 π
    · simp [h]
    · simp [h]
  have h3 : ∫ p in polarCoord.target, H p =
      ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, H (r, θ) := by
    rw [polarCoord_target, Measure.volume_eq_prod]
    exact setIntegral_prod H hHi.integrableOn
  have h4 : ∀ r : ℝ, ∫ θ in Ioo (-π) π, H (r, θ) =
      (Ico a b).indicator (fun r => r • ∫ θ in Ioo 0 π, f (circleMap 0 r θ)) r := by
    intro r
    have hsub : Ioo 0 π ⊆ Ioo (-π) π := Ioo_subset_Ioo_left (by linarith [Real.pi_pos])
    by_cases h : r ∈ Ico a b
    · rw [indicator_of_mem h, ← integral_smul]
      have : ∀ θ, H (r, θ) = (Ioo 0 π).indicator (fun θ => r • f (circleMap 0 r θ)) θ := by
        intro θ
        by_cases hθ : θ ∈ Ioo 0 π
        · simp [hH, hS, indicator, h, hθ]
        · simp [hH, hS, indicator, h, hθ]
      simp_rw [this]
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub]
    · rw [indicator_of_notMem h]
      refine (setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)).trans (integral_zero _ _)
      simp [hH, hS, indicator, h]
  have h5 : ∀ r : ℝ, ∫ θ in Ioo 0 π, f (circleMap 0 r θ) =
      ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) := by
    intro r
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  rw [h1, h2, h3]
  simp_rw [h4, h5]
  rw [setIntegral_indicator measurableSet_Ico,
    show Ioi (0 : ℝ) ∩ Ico a b = Ico a b from inter_eq_right.2 (fun r hr => lt_of_lt_of_le ha hr.1),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ → F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im}) :
    ∫ z in {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im}, f z =
      ∫ r in a..b, r • ∫ θ in 0..π, f (circleMap 0 r θ) :=
  setIntegral_halfAnnulus_eq_integral_circleMap_aux ha hab hf
