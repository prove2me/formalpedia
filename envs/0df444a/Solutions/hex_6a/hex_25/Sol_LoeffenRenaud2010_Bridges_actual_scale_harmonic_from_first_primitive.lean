-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_scale_harmonic_from_first_primitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:48:44.385481+00:00
-- url     : https://prove2.me/submissions/d1a2f29d-78a4-4d7c-8928-e8cdf730ebca

import Theorems.hex_3a.hex_7e.Thm_LoeffenRenaud2010_Bridges_actual_primitive_jump_integral_right_derivative
import Theorems.hex_2e.hex_4f.Thm_LoeffenRenaud2010_Bridges_generator_residual_from_differentiated_primitive
import Theorems.hex_97.hex_d6.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_integrable_and_unbounded_standing
import Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
import Theorems.hex_f5.hex_96.Thm_AvramDividend_Classical_scaleFunction_contDiffOn_two_of_sigma_pos
import Theorems.hex_55.hex_57.Thm_AvramDividend_Classical_avram_wave4_05a_primitive_jump_integral_hasDerivAt_on_compact
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative W)
    (hi : ∀ t > 0, X.GeneratorIntegrable (LoeffenRenaud2010.integratedScale W) t)
    (hRes : ∀ t > 0, X.generator (LoeffenRenaud2010.integratedScale W) t-
      q*LoeffenRenaud2010.integratedScale W t=1) :
    ∀ x > 0, X.generator W x-q*W x=0 := by
  let I := LoeffenRenaud2010.integratedScale W
  let JI := fun t => ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand I t y ∂X.ν
  let JW := fun t => ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand W t y ∂X.ν
  have hI := (LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative W hW.2.2.1).2
  have hD (t : ℝ) (ht : 0 < t) : iteratedDeriv 2 I t = deriv W t := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact (hI z hz).deriv
  have hRes' (t : ℝ) (ht : 0 < t) : X.σ^2/2*deriv W t+X.c*W t+JI t-q*I t=1 := by
    have H := hRes t ht
    change X.generator I t-q*I t=1 at H
    rw [SpectrallyNegativeLevy.generator,hD t ht,show deriv I t=W t from (hI t ht).deriv] at H
    exact H
  intro x hx
  have hdW : DifferentiableAt ℝ W x :=
    (hC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hR : HasDerivWithinAt JI (JW x) (Ioi x) x :=
    (LoeffenRenaud2010.Bridges.actual_primitive_jump_integral_right_derivative
      X q W hW hm hC hLip hi x hx).mono Ioi_subset_Ici_self
  have h2 (hs : X.σ ≠ 0) : HasDerivAt JI (JW x) x := by
    have hσ : 0 < X.σ := lt_of_le_of_ne X.σ_nonneg (Ne.symm hs)
    have hnbv : ¬ X.BoundedVariation := fun h => hs h.1
    have hS := (LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing X hm).2 hX hnbv
    have hC2 := AvramDividend.Classical.scaleFunction_contDiffOn_two_of_sigma_pos X hS q hq W hW hσ
    exact AvramDividend.Classical.avram_wave4_05a_primitive_jump_integral_hasDerivAt_on_compact
      X hS hnbv q hq W hW (x+2) (x/2) (x+1) (by positivity) (by linarith) (by linarith)
      (hC2.mono Ioo_subset_Ioi_self) x ⟨by linarith,lt_add_one x⟩
  exact LoeffenRenaud2010.Bridges.generator_residual_from_differentiated_primitive I W JI JW
    X.σ X.c q x hx hI hdW hRes' hR h2
