-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.exp_compensator_change_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:51:10.514743+00:00
-- url     : https://prove2.me/submissions/0477a0b4-08d9-45f3-ae01-9d1289957556

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (T : Mechanism.Parameters) :
    Integrable (fun z : Time => 1 - Real.exp (-(z:ℝ)) - (if z < 1 then (z:ℝ) else 0)) T.jumps := by
  let k := fun z : Time => min (1:ℝ) ((z:ℝ)^2)
  have hk : Measurable k := by unfold k; fun_prop
  have hki : Integrable k T.jumps := by
    refine (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => le_min zero_le_one (sq_nonneg _))).mp ?_
    have he (z : Time) : ENNReal.ofReal (k z) = min 1 ((z:Mass)^2) := by
      simp only [k, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_pow z.coe_nonneg]
      rw [ENNReal.ofReal_coe_nnreal]
    simpa only [he] using T.second_order_integrable.ne
  apply hki.mono' (by
    exact (((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.const_sub _).sub
      (Measurable.ite measurableSet_Iio NNReal.continuous_coe.measurable measurable_const)).aestronglyMeasurable)
  filter_upwards [] with z
  change ‖1 - Real.exp (-(z:ℝ)) - (if z < 1 then (z:ℝ) else 0)‖ ≤ k z
  by_cases hz : z < 1
  · have hz' : (z:ℝ) < 1 := by exact_mod_cast hz
    have hz0 : 0 ≤ (z:ℝ) := z.coe_nonneg
    have he : |-(z:ℝ)| ≤ 1 := by simpa [abs_of_nonneg hz0] using hz'.le
    have h := Real.norm_exp_sub_one_sub_id_le he
    have hs : (z:ℝ)^2 ≤ 1 := by nlinarith
    dsimp only [k]
    rw [min_eq_right hs, if_pos hz, Real.norm_eq_abs]
    rw [show 1 - Real.exp (-(z:ℝ)) - (z:ℝ) =
      -(Real.exp (-(z:ℝ)) - 1 - (-(z:ℝ))) by ring, abs_neg]
    simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg hz0] using h
  · have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast le_of_not_gt hz
    have he : Real.exp (-(z:ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr z.coe_nonneg)
    have hs : 1 ≤ (z:ℝ)^2 := by nlinarith
    dsimp only [k]
    rw [min_eq_left hs, if_neg hz, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr he)]
    linarith [Real.exp_pos (-(z:ℝ))]
