-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_generator_mean_rate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:39:21.496235+00:00
-- url     : https://prove2.me/submissions/bad6f7cd-6525-4841-9d6f-b121fc38d79d

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K x : ℝ) :
    X.GeneratorIntegrable (fun z => S+K*z) x ∧
    X.generator (fun z => S+K*z) x = K*LoeffenRenaud2010.meanRate X := by
  let f := fun z : ℝ => S+K*z
  have hd (z : ℝ) : HasDerivAt f K z := (hasDerivAt_const_mul K).const_add S
  have hD : deriv f = fun _ => K := funext (fun z => (hd z).deriv)
  have hD2 : iteratedDeriv 2 f = 0 := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hD]
    ext z
    simp
  have hJ : EqOn (SpectrallyNegativeLevy.generatorIntegrand f x)
      (fun y => (Iic (-1 : ℝ)).indicator (fun z => K*z) y) (Iio (0 : ℝ)) := by
    intro y hy
    change y < 0 at hy
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hD]
    by_cases h : y ≤ -1
    · have hnot : y ∉ Ioo (-1 : ℝ) 1 := fun k => (not_lt_of_ge h) k.1
      simp only [Set.indicator_of_mem (mem_Iic.mpr h),Set.indicator_of_notMem hnot, mul_zero,sub_zero,f]
      ring
    · have hmem : y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_not_ge h,hy.trans (by norm_num)⟩
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem (show y ∉ Iic (-1 : ℝ) from h),Pi.one_apply,mul_one,f]
      ring
  have hlargeNeg : IntegrableOn (fun y : ℝ => -y) (Iic (-1 : ℝ)) X.ν := by
    apply (lintegral_ofReal_ne_top_iff_integrable measurable_id.neg.aestronglyMeasurable ?_).mp
    · exact hmean.ne
    · filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iic (a := (-1 : ℝ)))] with y hy
      exact neg_nonneg.mpr (le_trans hy (by norm_num))
  have hlarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) X.ν := by
    have H := hlargeNeg.neg
    change IntegrableOn (fun y : ℝ => -(-y)) (Iic (-1 : ℝ)) X.ν at H
    simpa only [Pi.neg_apply,neg_neg] using H
  have hI : Iic (-1 : ℝ) ⊆ Iio 0 := fun _ h => mem_Iio.mpr ((mem_Iic.mp h).trans_lt (by norm_num))
  have hlargeK : IntegrableOn (fun y : ℝ => K*y) (Iic (-1 : ℝ)) X.ν := hlarge.const_mul K
  refine ⟨(integrableOn_congr_fun hJ measurableSet_Iio).mpr
    ((hlargeK.integrable_indicator measurableSet_Iic).integrableOn),?_⟩
  change X.generator f x = _
  rw [SpectrallyNegativeLevy.generator,hD,hD2,setIntegral_congr_fun measurableSet_Iio hJ,
    setIntegral_indicator measurableSet_Iic,inter_eq_right.mpr hI,integral_const_mul]
  simp only [Pi.zero_apply,mul_zero,zero_add,LoeffenRenaud2010.meanRate]
  ring
