-- Prove2me | solution 1 for Auto.aux_reduction_orientation_zero_alpha0_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:00.283982+00:00
-- url     : https://prove2.me/submissions/fb1a6454-bffb-4d77-9356-441c7f0ad889

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_11.hex_b0.Thm_Auto_aux_reduction_fixed_scaling_up
public import Theorems.hex_d9.hex_b1.Thm_Auto_aux_reduction_two_bump_seven_six
public import Theorems.hex_a9.hex_2e.Thm_Auto_aux_reduction_fixed_scaling_w0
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
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) := by
  have hmax : 0 < max t0 t1 := lt_of_lt_of_le ht0 (le_max_left _ _)
  have hpair :
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
        (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1) := by
    have hraw := aux_reduction_two_bump_seven_six (-w1) w1 t0 t1 ht0 ht1
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) =
        ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          rw [show -w1 - p = -(w1 + p) by ring,
            aux_scaledBracketBumpReal_neg]
      _ ≤ (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) ((-w1) - w1) := hraw
      _ = (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1) := by
          have hneg :
              scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) ((-w1) - w1) =
                scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1) := by
            rw [show -w1 - w1 = -(2 * w1) by ring,
              aux_scaledBracketBumpReal_neg]
          rw [hneg]
  have hlamnon : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam w0 :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hB0non : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hB1non : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1)
      (2 * w1) := aux_scaledBracketBumpReal_nonneg _ _ _ hmax
  have hB2non : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1)
      (Real.sqrt 2 * w1) := aux_scaledBracketBumpReal_nonneg _ _ _ hmax
  have hlam_scale := aux_reduction_fixed_scaling_w0 lam w0 hlam
  have hsquare : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  have harg : Real.sqrt 2 * (Real.sqrt 2 * w1) = 2 * w1 := by
    calc
      Real.sqrt 2 * (Real.sqrt 2 * w1) = (Real.sqrt 2 * Real.sqrt 2) * w1 := by ring
      _ = 2 * w1 := by rw [hsquare]
  have hscale : scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) := by
    simpa [harg] using aux_reduction_fixed_scaling_up (max t0 t1) (Real.sqrt 2 * w1) hmax
  calc
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) =
      scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
        calc
          (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
                scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) =
            ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
              (scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
                scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
              apply integral_congr_ae
              filter_upwards [] with p
              ring
          _ = scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
              ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
                scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) :=
              integral_const_mul _ _
    _ ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        ((2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1)) :=
      mul_le_mul_of_nonneg_left hpair hlamnon
    _ ≤ (2 * scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0)) *
        ((2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1)) :=
      mul_le_mul_of_nonneg_right hlam_scale
        (mul_nonneg (by positivity) hB1non)
    _ = (2 : ℝ) ^ (7 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (2 * w1)) := by ring
    _ ≤ (2 : ℝ) ^ (7 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1)) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hscale hB0non
      · positivity
    _ ≤ (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1)) := by
      have hprod := mul_nonneg hB0non hB2non
      norm_num [pow_succ]
      nlinarith
    _ = (2 : ℝ) ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) := by ring
end Auto
