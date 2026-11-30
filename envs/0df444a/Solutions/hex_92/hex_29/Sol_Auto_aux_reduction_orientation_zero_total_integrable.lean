-- Prove2me | solution 1 for Auto.aux_reduction_orientation_zero_total_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:16.18814+00:00
-- url     : https://prove2.me/submissions/40b255af-8c2c-4024-9a82-c61c3b0028b7

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_81.hex_8d.Thm_Auto_aux_reduction_seven_six_product_integrable
public import Theorems.hex_76.hex_f7.Thm_Auto_aux_reduction_orientation_zero_alpha1_integrable
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
  have hpair : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
    have hbase := aux_reduction_seven_six_product_integrable (-w1) w1 t0 t1 ht0 ht1
    convert hbase using 1
    funext p
    rw [show -w1 - p = -(w1 + p) by ring,
      aux_scaledBracketBumpReal_neg]
  have hzero : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
    convert hpair.const_mul (scaledBracketBumpReal (7 / 6 : ℝ) lam w0) using 1
    funext p
    ring
  have hone := aux_reduction_orientation_zero_alpha1_integrable w0 w1 lam t0 t1
    hlam ht0 ht1
  rw [show (fun p : ℝ =>
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) =
      (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) by
    funext p
    ring]
  exact hzero.add hone
end Auto
