-- Prove2me | solution 1 for Auto.aux_reduction_orientation_one_total_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:21.681244+00:00
-- url     : https://prove2.me/submissions/7fb60290-6cb6-4052-87c0-dbfac50df150

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a1.hex_47.Thm_Auto_aux_reduction_seven_six_bump_le_inv
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Integrable (fun p : ℝ =>
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by
  let A : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) lam w₀
  let D : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)
  let f : ℝ → ℝ := fun p =>
    (A + scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D
  let g : ℝ → ℝ := fun p =>
    (A + lam⁻¹) * scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D
  have hsqrt : Real.sqrt (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hbase : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) :=
    aux_integrable_scaledBracketBumpReal (7 / 6 : ℝ) t₀ (by norm_num) ht₀
  have hscaled : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p)) :=
    hbase.comp_mul_left' hsqrt
  have hg : Integrable g := by
    simpa [g, mul_assoc, mul_left_comm, mul_comm] using
      (hscaled.const_mul ((A + lam⁻¹) * D))
  have hcont : Continuous f := by
    have hlamBase : Continuous (fun p : ℝ => 1 + |lam⁻¹ * (w₀ + p)|) := by
      fun_prop
    have ht₀Base : Continuous (fun p : ℝ => 1 + |t₀⁻¹ * (Real.sqrt 2 * p)|) := by
      fun_prop
    have hlamC : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hlamBase.continuousAt.rpow_const (Or.inl (by positivity))
    have ht₀C : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact ht₀Base.continuousAt.rpow_const (Or.inl (by positivity))
    exact ((continuous_const.add hlamC).mul ht₀C).mul continuous_const
  refine hg.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with p
  have hA : 0 ≤ A := by
    dsimp [A]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have htrans : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hmid : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht₀
  have hD : 0 ≤ D := by
    dsimp [D]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  have hbound : scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) ≤ lam⁻¹ :=
    aux_reduction_seven_six_bump_le_inv lam (w₀ + p) hlam
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (add_nonneg hA htrans) hmid) hD)]
  calc
    (A + scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D =
      (A + scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
        (scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D) := by ring
    _ ≤ (A + lam⁻¹) *
        (scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hbound A) (mul_nonneg hmid hD)
    _ = (A + lam⁻¹) * scaledBracketBumpReal (7 / 6 : ℝ) t₀
        (Real.sqrt 2 * p) * D := by ring
end Auto
