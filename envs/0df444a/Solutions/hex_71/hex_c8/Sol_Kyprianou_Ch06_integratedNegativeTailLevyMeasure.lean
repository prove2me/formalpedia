-- Prove2me | solution 1 for Kyprianou.Ch06.integratedNegativeTailLevyMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:32:45.399933+00:00
-- url     : https://prove2.me/submissions/583791ef-398f-495c-b85e-33e31273d6f9

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The integrated negative tail is a Lévy measure when its unit Laplace kernel is integrable. -/
theorem solution (nu : Measure ℝ) (c : ℝ) (hc : 0 < c)
    (hfin : ∀ t : ℝ, 0 < t → nu (Iio (-t)) ≠ ⊤)
    (hInt : IntegrableOn (fun t : ℝ =>
      (1 - Real.exp (-t)) * (nu (Iio (-t))).toReal) (Ioi 0)) :
    ∃ m : Measure NNReal,
      (∀ A : Set NNReal, MeasurableSet A →
        m A = ENNReal.ofReal c *
          (∫⁻ y in A ∩ Ioi (0 : NNReal),
            nu (Iio (-(y : ℝ))) ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))))) ∧
      m {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y:ℝ)) ∂m) < ⊤ ∧
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q*(y:ℝ))) ∂m).toReal =
          c * ∫ t in Ioi (0:ℝ), (1 - Real.exp (-q*t)) * (nu (Iio (-t))).toReal := by
  let v := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
  let w (y : NNReal) := nu (Iio (-(y:ℝ)))
  let g := (Ioi (0:NNReal)).indicator w
  let m := v.withDensity (fun y => ENNReal.ofReal c * g y)
  have hwR : Measurable (fun t : ℝ => nu (Iio (-t))) :=
    (show Antitone (fun t : ℝ => nu (Iio (-t))) from fun _ _ hab =>
      measure_mono (Iio_subset_Iio (neg_le_neg hab))).measurable
  have hw : Measurable w := hwR.comp NNReal.continuous_coe.measurable
  have hg : Measurable g := hw.indicator measurableSet_Ioi
  have hd : Measurable (fun y => ENNReal.ofReal c * g y) := measurable_const.mul hg
  have hm (A : Set NNReal) (hA : MeasurableSet A) :
      m A = ENNReal.ofReal c * ∫⁻ y in A ∩ Ioi (0:NNReal), w y ∂v := by
    dsimp only [m]
    rw [withDensity_apply _ hA,lintegral_const_mul _ hg,lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,inter_comm]
  have htransform (H : ℝ → ENNReal) (hH : Measurable H) :
      (∫⁻ y, H (y:ℝ) ∂m) =
        ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ), nu (Iio (-t)) * H t := by
    dsimp only [m]
    rw [lintegral_withDensity_eq_lintegral_mul _ hd
      (show Measurable (fun y : NNReal => H (y:ℝ)) from hH.comp NNReal.continuous_coe.measurable)]
    simp only [Pi.mul_apply,mul_assoc]
    rw [lintegral_const_mul _ (show Measurable (fun y : NNReal => g y * H (y:ℝ)) from
      hg.mul (hH.comp NNReal.continuous_coe.measurable))]
    have he : (fun y : NNReal => g y * H (y:ℝ)) =
        (Ioi (0:NNReal)).indicator (fun y => w y * H (y:ℝ)) := by
      funext y
      by_cases hy : y ∈ Ioi (0:NNReal) <;> simp [g,hy]
    rw [he]
    dsimp only [v]
    rw [lintegral_map (show Measurable ((Ioi (0:NNReal)).indicator (fun y => w y * H (y:ℝ))) from
      (hw.mul (hH.comp NNReal.continuous_coe.measurable)).indicator measurableSet_Ioi)
      continuous_real_toNNReal.measurable]
    rw [← lintegral_indicator measurableSet_Ici,← lintegral_indicator measurableSet_Ioi]
    congr 1
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · have ht' : Real.toNNReal t ∈ Ioi (0:NNReal) := Real.toNNReal_pos.mpr ht
      rw [indicator_of_mem (show t ∈ Ici (0:ℝ) from ht.le),
        indicator_of_mem ht']
      dsimp only [w]
      rw [Real.coe_toNNReal _ ht.le]
      rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
      by_cases h : 0 ≤ t
      · rw [indicator_of_mem (show t ∈ Ici (0:ℝ) from h)]
        rw [indicator_of_notMem (show Real.toNNReal t ∉ Ioi (0:NNReal) from
          fun hpos => ht (Real.toNNReal_pos.mp hpos))]
      · rw [indicator_of_notMem (show t ∉ Ici (0:ℝ) from h)]
  have hkernel (q : ℝ) (hq : 0 ≤ q) :
      (∫⁻ y : NNReal, ENNReal.ofReal (1-Real.exp (-q*(y:ℝ))) ∂m) =
        ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ),
          ENNReal.ofReal ((1-Real.exp (-q*t)) * (nu (Iio (-t))).toReal) := by
    rw [htransform (fun t => ENNReal.ofReal (1-Real.exp (-q*t))) (by fun_prop)]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht'.le))),
      ENNReal.ofReal_toReal (hfin t ht'),mul_comm]
  have hunit : (∫⁻ y : NNReal, ENNReal.ofReal (1-Real.exp (-(y:ℝ))) ∂m) < ⊤ := by
    have he := hkernel 1 zero_le_one
    simp only [neg_one_mul] at he
    rw [he,← ofReal_integral_eq_lintegral_ofReal hInt]
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) ENNReal.toReal_nonneg
  refine ⟨m,hm,?_,?_,?_⟩
  · rw [hm _ (measurableSet_singleton 0)]
    simp
  · apply lt_of_le_of_lt (lintegral_mono (show ∀ y : NNReal,
      ENNReal.ofReal (min 1 (y:ℝ)) ≤ 2 * ENNReal.ofReal (1-Real.exp (-(y:ℝ))) from ?_))
    · rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top (by norm_num) hunit
    · intro y
      have hy := y.coe_nonneg
      have hE := Real.add_one_le_exp (y:ℝ)
      have hh : Real.exp (-(y:ℝ)) ≤ 1/(1+(y:ℝ)) := by
        rw [Real.exp_neg]
        rw [← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hy1 : (y:ℝ) ≤ 1
      · rw [min_eq_right hy1]
        have h : (y:ℝ) ≤ 2 * (1 - 1/(1+(y:ℝ))) := by
          have hz : (y:ℝ) * (1+(y:ℝ)) ≤ 2*(y:ℝ) := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
          have hdiv := (le_div_iff₀ (show 0 < 1+(y:ℝ) by positivity)).2 hz
          calc
            (y:ℝ) ≤ 2*(y:ℝ)/(1+(y:ℝ)) := hdiv
            _ = 2*(1-1/(1+(y:ℝ))) := by field_simp <;> ring
        linarith
      · rw [min_eq_left (le_of_not_ge hy1)]
        have h : 1/(1+(y:ℝ)) ≤ 1/2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          linarith
        linarith
  · intro q hq
    rw [hkernel q hq,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
    congr 1
    apply (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.le))) ENNReal.toReal_nonneg
    · exact ((measurable_const.sub ((measurable_const.mul measurable_id).exp)).mul hwR.ennreal_toReal).aestronglyMeasurable
