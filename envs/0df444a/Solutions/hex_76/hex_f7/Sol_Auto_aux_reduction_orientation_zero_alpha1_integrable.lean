-- Prove2me | solution 1 for Auto.aux_reduction_orientation_zero_alpha1_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:07.508141+00:00
-- url     : https://prove2.me/submissions/5e6ec865-666b-47d0-8add-72bd20f8b754

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a1.hex_47.Thm_Auto_aux_reduction_seven_six_bump_le_inv
public import Theorems.hex_81.hex_8d.Thm_Auto_aux_reduction_seven_six_product_integrable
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
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
  have hbase := aux_reduction_seven_six_product_integrable (-w0) (-w1) lam t0 hlam ht0
  have hmajor : Integrable (fun p : ℝ => t1⁻¹ *
      (scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p))) :=
    hbase.const_mul t1⁻¹
  have hcont : Continuous (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
    have hlamBase : Continuous (fun p : ℝ => 1 + |lam⁻¹ * (w0 + p)|) := by
      fun_prop
    have ht0Base : Continuous (fun p : ℝ => 1 + |t0⁻¹ * (w1 + p)|) := by
      fun_prop
    have ht1Base : Continuous (fun p : ℝ => 1 + |t1⁻¹ * (w1 - p)|) := by
      fun_prop
    have hlamC : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hlamBase.continuousAt.rpow_const (Or.inl (by positivity))
    have ht0C : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact ht0Base.continuousAt.rpow_const (Or.inl (by positivity))
    have ht1C : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact ht1Base.continuousAt.rpow_const (Or.inl (by positivity))
    exact (hlamC.mul ht0C).mul ht1C
  refine hmajor.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with p
  have hleft : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hmid : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht0
  have hright : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht1
  have hle := aux_reduction_seven_six_bump_le_inv t1 (w1 - p) ht1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hleft hmid) hright),
    show -w0 - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
    show -w1 - p = -(w1 + p) by ring, aux_scaledBracketBumpReal_neg]
  calc
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) ≤
      (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) * t1⁻¹ := by
        apply mul_le_mul_of_nonneg_left hle
        exact mul_nonneg hleft hmid
    _ = t1⁻¹ *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) := by ring
end Auto
