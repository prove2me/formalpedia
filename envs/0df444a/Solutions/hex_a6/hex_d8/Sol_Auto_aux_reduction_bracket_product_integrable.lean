-- Prove2me | solution 1 for Auto.aux_reduction_bracket_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:31.963977+00:00
-- url     : https://prove2.me/submissions/3a96315e-d363-4e2e-8065-4fdd340dc69e

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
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
theorem _root_.solution
    (a s₀ s₁ : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) s₀ (a + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) s₁ p) := by
  have hbase : Integrable (fun p : ℝ => scaledBracketBumpReal (7 / 6 : ℝ) s₁ p) :=
    aux_integrable_scaledBracketBumpReal (7 / 6 : ℝ) s₁ (by norm_num) hs₁
  refine (hbase.const_mul s₀⁻¹).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hleftBase : Continuous (fun p : ℝ => 1 + |s₀⁻¹ * (a + p)|) := by fun_prop
    have hrightBase : Continuous (fun p : ℝ => 1 + |s₁⁻¹ * p|) := by fun_prop
    have hleft : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) s₀ (a + p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hleftBase.continuousAt.rpow_const (Or.inl (by positivity))
    have hright : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) s₁ p) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hrightBase.continuousAt.rpow_const (Or.inl (by positivity))
    exact hleft.mul hright
  · filter_upwards [] with p
    have hleft : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) s₀ (a + p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs₀
    have hright : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) s₁ p :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs₁
    have hle : scaledBracketBumpReal (7 / 6 : ℝ) s₀ (a + p) ≤ s₀⁻¹ := by
      unfold scaledBracketBumpReal
      have hbase : 1 ≤ 1 + |s₀⁻¹ * (a + p)| := by
        linarith [abs_nonneg (s₀⁻¹ * (a + p))]
      have hpow : Real.rpow (1 + |s₀⁻¹ * (a + p)|) (-(7 / 6 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
      calc
        s₀⁻¹ * Real.rpow (1 + |s₀⁻¹ * (a + p)|) (-(7 / 6 : ℝ)) ≤
            s₀⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hs₀.le)
        _ = s₀⁻¹ := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft hright)]
    exact mul_le_mul_of_nonneg_right hle hright
end Auto
