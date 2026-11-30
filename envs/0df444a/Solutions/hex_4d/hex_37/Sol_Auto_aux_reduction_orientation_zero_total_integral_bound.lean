-- Prove2me | solution 1 for Auto.aux_reduction_orientation_zero_total_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:04.533865+00:00
-- url     : https://prove2.me/submissions/b63edaf4-2760-4eed-80bf-11167ab76fe4

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_81.hex_8d.Thm_Auto_aux_reduction_seven_six_product_integrable
public import Theorems.hex_76.hex_f7.Thm_Auto_aux_reduction_orientation_zero_alpha1_integrable
public import Theorems.hex_48.hex_33.Thm_Auto_aux_reduction_orientation_zero_alpha0_integral_bound
public import Theorems.hex_9d.hex_db.Thm_Auto_aux_reduction_orientation_zero_alpha1_integral_bound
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
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (ht0lam : t0 ≤ lam) (ht1lam : t1 ≤ lam) :
    (∫ p : ℝ,
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by
  have hpair : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
    have hbase := aux_reduction_seven_six_product_integrable (-w1) w1 t0 t1 ht0 ht1
    convert hbase using 1
    funext p
    rw [show -w1 - p = -(w1 + p) by ring,
      aux_scaledBracketBumpReal_neg]
  have h0 : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
    convert hpair.const_mul (scaledBracketBumpReal (7 / 6 : ℝ) lam w0) using 1
    funext p
    ring
  have h1 := aux_reduction_orientation_zero_alpha1_integrable w0 w1 lam t0 t1
    hlam ht0 ht1
  have hI0 := aux_reduction_orientation_zero_alpha0_integral_bound w0 w1 lam t0 t1
    hlam ht0 ht1
  have hI1 := aux_reduction_orientation_zero_alpha1_integral_bound w0 w1 lam t0 t1
    hlam ht0 ht1 ht0lam ht1lam
  calc
    (∫ p : ℝ,
        (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) =
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) +
        ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
        rw [← integral_add h0 h1]
        apply integral_congr_ae
        filter_upwards [] with p
        ring
    _ ≤ (2 : ℝ) ^ (9 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) +
        (2 : ℝ) ^ (9 : ℕ) *
          (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) :=
      add_le_add hI0 hI1
    _ = (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by ring
end Auto
