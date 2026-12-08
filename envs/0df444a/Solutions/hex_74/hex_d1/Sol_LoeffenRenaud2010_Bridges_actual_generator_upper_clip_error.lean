-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_generator_upper_clip_error
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:49:27.153897+00:00
-- url     : https://prove2.me/submissions/e58bb127-bca7-4cb9-81ef-f8649d297ae0

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w f : ℝ → ℝ) (M K x : ℝ) (hM : 0 < M) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hf : Measurable f) (hw : Measurable w)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-M)) X.ν)
    (hE : ∀ t ≥ -M, f t=w t)
    (hB : ∀ t < -M, 0 ≤ f t-w t ∧ f t-w t ≤ K*(-t))
    (hWi : X.GeneratorIntegrable w x) :
    f x=w x ∧ deriv f x=deriv w x ∧ X.GeneratorIntegrable f x ∧
      X.generator f x ≤ X.generator w x + K*(∫ y in Iic (-M), |y| ∂X.ν) := by
  let μ := X.ν.restrict (Iio (0 : ℝ))
  let C := fun y => f (x+y)-w (x+y)
  let E := (Iic (-M)).indicator (fun y : ℝ => K * |y|)
  have heq : f =ᶠ[𝓝 x] w :=
    (eventually_gt_nhds (show -M < x by linarith)).mono fun u hu => hE u hu.le
  have heq₀ : f x = w x := heq.self_of_nhds
  have heq₁ : deriv f x = deriv w x := heq.deriv_eq
  have heq₂ : iteratedDeriv 2 f x = iteratedDeriv 2 w x := heq.iteratedDeriv_eq 2
  have hKern : SpectrallyNegativeLevy.generatorIntegrand f x =
      fun y => SpectrallyNegativeLevy.generatorIntegrand w x y+C y := by
    funext y
    dsimp [C,SpectrallyNegativeLevy.generatorIntegrand]
    rw [heq₀,heq₁]
    linarith
  have hCM : Measurable C := by
    exact (hf.comp (measurable_const.add measurable_id)).sub (hw.comp (measurable_const.add measurable_id))
  have hBound (y : ℝ) : 0 ≤ C y ∧ C y ≤ E y := by
    by_cases h : -M ≤ x+y
    · have hC : C y = 0 := by dsimp [C]; rw [hE _ h,sub_self]
      rw [hC]
      exact ⟨le_rfl, indicator_nonneg (fun _ _ => mul_nonneg hK (abs_nonneg _)) _⟩
    · have ht : x+y < -M := not_le.mp h
      have hy : y ∈ Iic (-M) := by
        change y ≤ -M
        linarith
      refine ⟨(hB _ ht).1,?_⟩
      rw [show E y = K * |y| by simp [E,indicator_of_mem hy],abs_of_nonpos (by linarith [mem_Iic.mp hy])]
      exact (hB _ ht).2.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hsub : Iic (-M) ⊆ Iio (0 : ℝ) := fun y hy => (mem_Iic.mp hy).trans_lt (neg_neg_of_pos hM)
  have hRest : μ.restrict (Iic (-M)) = X.ν.restrict (Iic (-M)) :=
    Measure.restrict_restrict_of_subset hsub
  have hEI : Integrable E μ := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    change Integrable (fun y : ℝ => K * |y|) (μ.restrict (Iic (-M)))
    rw [hRest]
    exact hm.const_mul K
  have hCI : Integrable C μ := hEI.mono' hCM.aestronglyMeasurable (ae_of_all _ (fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hBound y).1]
    exact (hBound y).2))
  have hFi : X.GeneratorIntegrable f x := by
    unfold SpectrallyNegativeLevy.GeneratorIntegrable at *
    rw [hKern]
    exact hWi.add hCI
  have hI : (∫ y, C y ∂μ) ≤ K*(∫ y in Iic (-M), |y| ∂X.ν) := by
    refine (integral_mono hCI hEI (fun y => (hBound y).2)).trans_eq ?_
    dsimp [E]
    rw [integral_indicator measurableSet_Iic]
    change (∫ y, K * |y| ∂(μ.restrict (Iic (-M)))) = _
    rw [hRest,integral_const_mul]
  refine ⟨heq₀,heq₁,hFi,?_⟩
  unfold SpectrallyNegativeLevy.generator
  rw [heq₂,heq₁,hKern,integral_add hWi hCI]
  dsimp [μ] at *
  linarith
