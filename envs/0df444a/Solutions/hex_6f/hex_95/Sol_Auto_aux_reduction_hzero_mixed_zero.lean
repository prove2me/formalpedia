-- Prove2me | solution 1 for Auto.aux_reduction_hzero_mixed_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:51.711244+00:00
-- url     : https://prove2.me/submissions/94de946d-b38a-4c35-a52f-ce5b35482c78

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a3.hex_3d.Thm_Auto_aux_reduction_fixed_scaling_down
public import Theorems.hex_5e.hex_f3.Thm_Auto_aux_reduction_hzero_orthogonal_dichotomy_zero
public import Theorems.hex_49.hex_f0.Thm_Auto_aux_reduction_hzero_orthogonal_constant
public import Theorems.hex_64.hex_82.Thm_Auto_aux_orthogonalDecay_from_domination
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (s t w0 w1 : ℝ) (hs : 0 < s) (ht : 0 < t) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
      8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_one : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have harg : (Real.sqrt 2 * w1) / Real.sqrt 2 = w1 := by
    field_simp [ne_of_gt hsqrt]
  have hdown : scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
      2 * scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1) := by
    simpa [harg] using aux_reduction_fixed_scaling_down t (Real.sqrt 2 * w1) ht
  have hleft :
      scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
        2 * (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by
    calc
      scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
          scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
            (2 * scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) :=
        mul_le_mul_of_nonneg_left hdown
          (aux_scaledBracketBumpReal_nonneg _ _ _ hs)
      _ = 2 * (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by ring
  have hraw := aux_orthogonalDecay_from_domination
    (A := 2 * Real.sqrt 2) (n₀ := (7 / 6 : ℝ)) (n₁ := (7 / 6 : ℝ))
    (s₀ := s) (s₁ := t) (u₀ := w0 - w1) (u₁ := Real.sqrt 2 * w1)
    (p₀ := w0 + w1) (p₁ := Real.sqrt 2 * w0)
    (by positivity) (by nlinarith) (by norm_num) (by norm_num) hs ht
    (aux_reduction_hzero_orthogonal_dichotomy_zero w0 w1)
  have hsum : 0 ≤
      scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
        scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1) := by
    exact add_nonneg
      (mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hs)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht))
      (mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hs)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht))
  have hraw4 :
      scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1) ≤
        4 *
          (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by
    calc
      scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1) ≤
          max (Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ))
            (Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ)) *
            (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
                scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
              scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := hraw
      _ ≤ 4 *
          (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) :=
        mul_le_mul_of_nonneg_right aux_reduction_hzero_orthogonal_constant hsum
  calc
    scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
        2 * (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := hleft
    _ ≤ 2 * (4 *
        (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1))) :=
      mul_le_mul_of_nonneg_left hraw4 (by norm_num)
    _ = 8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by ring
end Auto
