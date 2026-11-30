-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_three_lt_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:33:10.474748+00:00
-- url     : https://prove2.me/submissions/f8bac29e-cd5e-48ce-8d41-4618030094a5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_02.hex_59.Thm_Auto_aux_inv_two_pi_lt_sixth
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg
public import Theorems.hex_4f.hex_4b.Thm_Auto_aux_C_faaDiBruno_zero_le
public import Theorems.hex_40.hex_12.Thm_Auto_aux_C_faaDiBruno_one_lt
public import Theorems.hex_f5.hex_36.Thm_Auto_aux_C_faaDiBruno_two_lt
public import Theorems.hex_91.hex_f4.Thm_Auto_aux_C_faaDiBruno_three_lt
public import Theorems.hex_52.hex_e4.Thm_Auto_aux_C_secondGaussianEstimate_three_eq
public import Theorems.hex_b6.hex_0b.Thm_Auto_aux_C_gaussianBumpEstimate_zero_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_secondGaussianEstimate 3 < 767070519557262336 := by
  have hG0 : C_gaussianBumpEstimate 0 ≤ 81 :=
    (constantGaussianBumpEstimate 0).2.1.le
  have hG1 : C_gaussianBumpEstimate 1 ≤ 95 :=
    (constantGaussianBumpEstimate 0).2.2.1.le
  have hG2 : C_gaussianBumpEstimate 2 ≤ 124 :=
    (constantGaussianBumpEstimate 0).2.2.2.1.le
  have hG3 : C_gaussianBumpEstimate 3 ≤ 176 :=
    (constantGaussianBumpEstimate 0).2.2.2.2.le
  have hF0 : C_faaDiBruno 0 ≤ 72 := aux_C_faaDiBruno_zero_le
  have hF1 : C_faaDiBruno 1 ≤ 27648 := (aux_C_faaDiBruno_one_lt).le
  have hF2 : C_faaDiBruno 2 ≤ 8852889600 := (aux_C_faaDiBruno_two_lt).le
  have hF3 : C_faaDiBruno 3 < 255689986286813184 := aux_C_faaDiBruno_three_lt
  have hq : (2 * Real.pi)⁻¹ ≤ (1 / 6 : ℝ) := (aux_inv_two_pi_lt_sixth).le
  have hq2 : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hq 2
  have hq3 : ((2 * Real.pi)⁻¹ : ℝ) ^ 3 ≤ (1 / 6 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hq 3
  have hA : ((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0 *
      C_faaDiBruno 3 < (1 / 6 : ℝ) ^ 3 * 81 * 255689986286813184 := by
    have hqGpos : 0 < ((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0 :=
      mul_pos (pow_pos (by positivity) _) aux_C_gaussianBumpEstimate_zero_pos
    have hqG : ((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0 ≤
        (1 / 6 : ℝ) ^ 3 * 81 :=
      mul_le_mul hq3 hG0 (aux_C_gaussianBumpEstimate_nonneg 0) (by norm_num)
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0 * C_faaDiBruno 3 =
          (((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0) * C_faaDiBruno 3 := by
        ring
      _ < (((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0) * 255689986286813184 :=
        mul_lt_mul_of_pos_left hF3 hqGpos
      _ ≤ ((1 / 6 : ℝ) ^ 3 * 81) * 255689986286813184 :=
        mul_le_mul_of_nonneg_right hqG (by norm_num)
      _ = (1 / 6 : ℝ) ^ 3 * 81 * 255689986286813184 := by ring
  have hBraw : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 *
      C_faaDiBruno 2 ≤ (1 / 6 : ℝ) ^ 2 * 95 * 8852889600 := by
    have hqG : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 ≤
        (1 / 6 : ℝ) ^ 2 * 95 :=
      mul_le_mul hq2 hG1 (aux_C_gaussianBumpEstimate_nonneg 1) (by norm_num)
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 * C_faaDiBruno 2 ≤
          ((1 / 6 : ℝ) ^ 2 * 95) * C_faaDiBruno 2 :=
        mul_le_mul_of_nonneg_right hqG (aux_C_faaDiBruno_nonneg 2)
      _ ≤ ((1 / 6 : ℝ) ^ 2 * 95) * 8852889600 :=
        mul_le_mul_of_nonneg_left hF2 (by norm_num)
      _ = (1 / 6 : ℝ) ^ 2 * 95 * 8852889600 := by ring
  have hB : 3 * ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 *
      C_faaDiBruno 2 ≤ 3 * (1 / 6 : ℝ) ^ 2 * 95 * 8852889600 := by
    calc
      3 * ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 * C_faaDiBruno 2 =
          3 * (((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 * C_faaDiBruno 2) := by
        ring
      _ ≤ 3 * ((1 / 6 : ℝ) ^ 2 * 95 * 8852889600) :=
        mul_le_mul_of_nonneg_left hBraw (by norm_num)
      _ = 3 * (1 / 6 : ℝ) ^ 2 * 95 * 8852889600 := by ring
  have hCraw : (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1 ≤
      (1 / 6 : ℝ) * 124 * 27648 := by
    have hqG : (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 ≤ (1 / 6 : ℝ) * 124 :=
      mul_le_mul hq hG2 (aux_C_gaussianBumpEstimate_nonneg 2) (by norm_num)
    calc
      (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1 ≤
          ((1 / 6 : ℝ) * 124) * C_faaDiBruno 1 :=
        mul_le_mul_of_nonneg_right hqG (aux_C_faaDiBruno_nonneg 1)
      _ ≤ ((1 / 6 : ℝ) * 124) * 27648 :=
        mul_le_mul_of_nonneg_left hF1 (by norm_num)
      _ = (1 / 6 : ℝ) * 124 * 27648 := by ring
  have hC : 3 * (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1 ≤
      3 * (1 / 6 : ℝ) * 124 * 27648 := by
    calc
      3 * (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1 =
          3 * ((2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1) := by ring
      _ ≤ 3 * ((1 / 6 : ℝ) * 124 * 27648) :=
        mul_le_mul_of_nonneg_left hCraw (by norm_num)
      _ = 3 * (1 / 6 : ℝ) * 124 * 27648 := by ring
  have hD : C_gaussianBumpEstimate 3 * C_faaDiBruno 0 ≤ 176 * 72 :=
    mul_le_mul hG3 hF0 (aux_C_faaDiBruno_nonneg 0) (by norm_num)
  rw [aux_C_secondGaussianEstimate_three_eq]
  calc
    8 * (((2 * Real.pi)⁻¹ : ℝ) ^ 3 * C_gaussianBumpEstimate 0 * C_faaDiBruno 3 +
        3 * ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * C_gaussianBumpEstimate 1 * C_faaDiBruno 2 +
        3 * (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1 +
        C_gaussianBumpEstimate 3 * C_faaDiBruno 0) <
        8 * ((1 / 6 : ℝ) ^ 3 * 81 * 255689986286813184 +
          3 * (1 / 6 : ℝ) ^ 2 * 95 * 8852889600 +
          3 * (1 / 6 : ℝ) * 124 * 27648 + 176 * 72) :=
      mul_lt_mul_of_pos_left
        (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hA hB) hC) hD)
        (by norm_num)
    _ = 767070519557262336 := by norm_num
end Auto
