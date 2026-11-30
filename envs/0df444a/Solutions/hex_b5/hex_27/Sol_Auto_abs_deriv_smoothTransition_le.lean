-- Prove2me | solution 1 for Auto.abs_deriv_smoothTransition_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:06:56.16715+00:00
-- url     : https://prove2.me/submissions/931f621c-88b4-4252-9978-802c077a18b9

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self


section
set_option autoImplicit true
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
private lemma exp_quadratic_bound {t : ℝ} (ht : 2 ≤ t) :
    t ^ 2 ≤ 4 * Real.exp (t - 2) := by
  have h := Real.add_one_le_exp ((t - 2) / 2)
  have he : Real.exp (t - 2) = Real.exp ((t - 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  nlinarith [Real.exp_pos ((t - 2) / 2)]
private lemma glue_deriv_ratio_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) :
    x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue y ≤
      4 * (expNegInvGlue x + expNegInvGlue y) ^ 2 := by
  have hxg := expNegInvGlue.nonneg x
  have hyg := expNegInvGlue.nonneg y
  by_cases hhalf : 1 / 2 ≤ x
  · have hi : x⁻¹ ≤ 2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hx).2 (by linarith)
    have hi0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
    have hi2 : x⁻¹ ^ 2 ≤ 4 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hi2 (mul_nonneg hxg hyg)
    nlinarith [sq_nonneg (expNegInvGlue x), sq_nonneg (expNegInvGlue y)]
  · have ht : 2 ≤ x⁻¹ := by rw [inv_eq_one_div]; exact (le_div_iff₀ hx).2 (by linarith)
    have hyi : y⁻¹ ≤ 2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hy).2 (by linarith)
    have hq := mul_le_mul_of_nonneg_right (exp_quadratic_bound ht)
      (Real.exp_pos (-x⁻¹)).le
    have he : Real.exp (x⁻¹ - 2) * Real.exp (-x⁻¹) = Real.exp (-2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hey : Real.exp (-2) ≤ Real.exp (-y⁻¹) := Real.exp_le_exp.mpr (by linarith)
    have hbase : x⁻¹ ^ 2 * expNegInvGlue x ≤ 4 * expNegInvGlue y := by
      simp only [expNegInvGlue, if_neg hx.not_ge, if_neg hy.not_ge]
      nlinarith [he]
    have hh := mul_le_mul_of_nonneg_right hbase hyg
    nlinarith [mul_nonneg hxg hyg, sq_nonneg (expNegInvGlue x)]
open FourierTransform SchwartzMap LineDeriv
end Auto
end
end

set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ 8 := by
  have hg (z : ℝ) : HasDerivAt expNegInvGlue
      (z⁻¹ ^ 2 * expNegInvGlue z) z := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) z
  have hd := (hg x).div ((hg x).add ((hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)))
    (Real.smoothTransition.pos_denom x).ne'
  have he : deriv Real.smoothTransition x =
      (expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
    convert hd.deriv using 1
    · unfold Real.smoothTransition
      rfl
    · dsimp
      ring
  have hg0 := expNegInvGlue.nonneg x
  have hg1 := expNegInvGlue.nonneg (1 - x)
  rw [he, abs_of_nonneg (by positivity)]
  by_cases hx : 0 < x
  · by_cases hy : 0 < 1 - x
    · apply (div_le_iff₀ (sq_pos_of_pos (Real.smoothTransition.pos_denom x))).2
      have h1 := glue_deriv_ratio_bound hx hy (by ring)
      have h2 := glue_deriv_ratio_bound hy hx (by ring)
      nlinarith
    · simp [expNegInvGlue.zero_of_nonpos (le_of_not_gt hy)]
  · simp [expNegInvGlue.zero_of_nonpos (le_of_not_gt hx)]
end Auto
