-- Prove2me | solution 1 for Auto.aux_reduction_orientation_one_alpha_zero_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:05.578815+00:00
-- url     : https://prove2.me/submissions/af34e0db-e3c5-44f6-9c8e-0a316f1f4ddc

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_6f.hex_5b.Thm_Auto_aux_reduction_orientation_one_total_integrable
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
    (w₀ w₁ lam t₀ t₁ : ℝ) (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by
  let f : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ *
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)
  let F : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ +
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)
  have hF : Integrable F :=
    aux_reduction_orientation_one_total_integrable w₀ w₁ lam t₀ t₁ hlam ht₀ ht₁
  have hcont : Continuous f := by
    have hbase : Continuous (fun p : ℝ => 1 + |t₀⁻¹ * (Real.sqrt 2 * p)|) := by
      fun_prop
    have hmid : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hbase.continuousAt.rpow_const (Or.inl (by positivity))
    exact (continuous_const.mul hmid).mul continuous_const
  refine hF.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with p
  have hA : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have htrans : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hmid : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht₀
  have hlast : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hA hmid) hlast)]
  dsimp [f, F]
  calc
    scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁) =
        scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ *
          (scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by ring
    _ ≤ (scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
          (scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right htrans) (mul_nonneg hmid hlast)
    _ = F p := by ring
end Auto
