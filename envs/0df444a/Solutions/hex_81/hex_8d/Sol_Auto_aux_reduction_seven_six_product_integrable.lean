-- Prove2me | solution 1 for Auto.aux_reduction_seven_six_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:20.533299+00:00
-- url     : https://prove2.me/submissions/d5abd699-3e51-4596-b6b4-28000342e0b9

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a1.hex_47.Thm_Auto_aux_reduction_seven_six_bump_le_inv
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (x0 x1 s0 s1 : ℝ) (hs0 : 0 < s0) (hs1 : 0 < s1) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) s1 (x1 - p)) := by
  have hbase : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p)) :=
    aux_integrable_scaledBracketBumpReal_translate (7 / 6 : ℝ) s0 x0
      (by norm_num) hs0
  refine (hbase.const_mul s1⁻¹).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hleftBase : Continuous (fun p : ℝ => 1 + |s0⁻¹ * (x0 - p)|) := by
      fun_prop
    have hrightBase : Continuous (fun p : ℝ => 1 + |s1⁻¹ * (x1 - p)|) := by
      fun_prop
    have hleft : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hleftBase.continuousAt.rpow_const (Or.inl (by positivity))
    have hright : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) s1 (x1 - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hrightBase.continuousAt.rpow_const (Or.inl (by positivity))
    exact hleft.mul hright
  · filter_upwards [] with p
    have hleft : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs0
    have hright : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) s1 (x1 - p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs1
    have hle := aux_reduction_seven_six_bump_le_inv s1 (x1 - p) hs1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft hright)]
    calc
      scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) s1 (x1 - p) ≤
        scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p) * s1⁻¹ :=
          mul_le_mul_of_nonneg_left hle hleft
      _ = s1⁻¹ * scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p) := by ring
end Auto
