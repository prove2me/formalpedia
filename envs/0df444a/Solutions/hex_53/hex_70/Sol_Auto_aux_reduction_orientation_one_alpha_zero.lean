-- Prove2me | solution 1 for Auto.aux_reduction_orientation_one_alpha_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:59.170166+00:00
-- url     : https://prove2.me/submissions/87b9af48-96da-419b-b4e0-1c1b2d97664f

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a3.hex_3d.Thm_Auto_aux_reduction_fixed_scaling_down
public import Theorems.hex_11.hex_b0.Thm_Auto_aux_reduction_fixed_scaling_up
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq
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
theorem _root_.solution (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) ≤
      2 ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁) := by
  let A : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) lam w₀
  let D : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)
  let f : ℝ → ℝ := fun p => A * scaledBracketBumpReal (7 / 6 : ℝ) t₀
    (Real.sqrt 2 * p) * D
  let g : ℝ → ℝ := fun p => A * scaledBracketBumpReal (7 / 6 : ℝ) t₀ p * D
  have hA : 0 ≤ A := by
    dsimp [A]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hD : 0 ≤ D := by
    dsimp [D]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  have hg : Integrable g := by
    have hbase := aux_integrable_scaledBracketBumpReal (7 / 6 : ℝ) t₀ (by norm_num) ht₀
    simpa [g, mul_assoc, mul_left_comm, mul_comm] using (hbase.const_mul (A * D))
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg
      (mul_nonneg hA (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)) hD
  have hpoint (p : ℝ) : f p ≤ g p := by
    dsimp [f, g]
    have hmid := aux_reduction_fixed_scaling_up t₀ p ht₀
    calc
      A * scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D =
          A * (scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D) := by ring
      _ ≤ A * (scaledBracketBumpReal (7 / 6 : ℝ) t₀ p * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hD) hA
      _ = A * scaledBracketBumpReal (7 / 6 : ℝ) t₀ p * D := by ring
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g p :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hg (ae_of_all _ hpoint)
  have hmass : (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) = 12 := by
    have h := aux_integral_scaledBracketBumpReal_eq (7 / 6 : ℝ) t₀ 0 (by norm_num) ht₀
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) =
          2 / ((7 / 6 : ℝ) - 1) := by
        simpa [aux_scaledBracketBumpReal_neg] using h
      _ = 12 := by norm_num
  have hval : (∫ p : ℝ, g p) = A * 12 * D := by
    dsimp [g]
    rw [integral_mul_const, integral_const_mul, hmass]
  have hscale : A ≤ 2 * scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) := by
    dsimp [A]
    convert aux_reduction_fixed_scaling_down lam (Real.sqrt 2 * w₀) hlam using 1;
      field_simp [Real.sqrt_ne_zero']
  have htarget : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) * D := by
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam) hD
  change (∫ p : ℝ, f p) ≤ _
  calc
    (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g p := hint
    _ = A * 12 * D := hval
    _ ≤ (2 * scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀)) * 12 * D := by
      gcongr
    _ ≤ 2 ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) * D := by
      norm_num
      nlinarith [htarget]
end Auto
