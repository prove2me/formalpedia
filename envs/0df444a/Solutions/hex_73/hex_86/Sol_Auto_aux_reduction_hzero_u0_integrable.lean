-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u0_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:50:14.680404+00:00
-- url     : https://prove2.me/submissions/9a8c8a61-a1d1-40f9-99d8-67a80db3b9e0

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_9e.hex_0f.Thm_Auto_aux_reduction_hzero_bump_le_inv
public import Theorems.hex_7f.hex_d0.Thm_Auto_aux_reduction_hzero_product_integrable
public import Theorems.hex_02.hex_e5.Thm_Auto_aux_reduction_hzero_bump_continuous
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
  have hprod : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) := by
    have h := aux_reduction_hzero_product_integrable (7 / 6 : ℝ) (7 / 6 : ℝ)
      d t0 (-w0) (-w1) (by norm_num) (by norm_num) hd ht0
    convert h using 1
    funext p
    rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
      show (-w1) - p = -(w1 + p) by ring, aux_scaledBracketBumpReal_neg]
  refine (hprod.const_mul t1⁻¹).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hdcont : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p)) :=
      (aux_reduction_hzero_bump_continuous (7 / 6 : ℝ) d).comp
        (continuous_const.add continuous_id)
    have ht0cont : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) :=
      (aux_reduction_hzero_bump_continuous (7 / 6 : ℝ) t0).comp
        (continuous_const.add continuous_id)
    have ht1cont : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) :=
      (aux_reduction_hzero_bump_continuous (7 / 6 : ℝ) t1).comp
        (continuous_const.sub continuous_id)
    exact (hdcont.mul ht0cont).mul ht1cont
  · filter_upwards [] with p
    have hleft : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) :=
      mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hd)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
    have hright : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ ht1
    have hle := aux_reduction_hzero_bump_le_inv (7 / 6 : ℝ) t1 (w1 - p)
      (by norm_num) ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft hright)]
    calc
      (scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) ≤
        (scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) * t1⁻¹ :=
        mul_le_mul_of_nonneg_left hle hleft
      _ = t1⁻¹ * (scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) := by ring
end Auto
