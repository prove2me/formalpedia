-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:27:06.836669+00:00
-- url     : https://prove2.me/submissions/090ea9fb-0591-4e3e-af3f-1e0cea60ace8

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
public import Theorems.hex_84.hex_aa.Thm_Auto_aux_C_secondGaussianEstimate_one_eq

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
    C_secondGaussianEstimate 1 < (2 : ℝ) ^ 22 := by
  have hG0 : C_gaussianBumpEstimate 0 ≤ 81 :=
    (constantGaussianBumpEstimate 0).2.1.le
  have hG1 : C_gaussianBumpEstimate 1 ≤ 95 :=
    (constantGaussianBumpEstimate 0).2.2.1.le
  have hF0 : C_faaDiBruno 0 ≤ 72 := aux_C_faaDiBruno_zero_le
  have hF1 : C_faaDiBruno 1 ≤ 27648 := (aux_C_faaDiBruno_one_lt).le
  have hq : (2 * Real.pi)⁻¹ ≤ (1 / 6 : ℝ) := (aux_inv_two_pi_lt_sixth).le
  have hA : (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 0 * C_faaDiBruno 1 ≤
      (1 / 6 : ℝ) * 81 * 27648 := by
    have hqG : (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 0 ≤ (1 / 6 : ℝ) * 81 :=
      mul_le_mul hq hG0 (aux_C_gaussianBumpEstimate_nonneg 0) (by norm_num)
    calc
      (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 0 * C_faaDiBruno 1 ≤
          ((1 / 6 : ℝ) * 81) * C_faaDiBruno 1 :=
        mul_le_mul_of_nonneg_right hqG (aux_C_faaDiBruno_nonneg 1)
      _ ≤ ((1 / 6 : ℝ) * 81) * 27648 :=
        mul_le_mul_of_nonneg_left hF1 (by norm_num)
      _ = (1 / 6 : ℝ) * 81 * 27648 := by ring
  have hB : C_gaussianBumpEstimate 1 * C_faaDiBruno 0 ≤ 95 * 72 :=
    mul_le_mul hG1 hF0 (aux_C_faaDiBruno_nonneg 0) (by norm_num)
  rw [aux_C_secondGaussianEstimate_one_eq]
  calc
    8 * ((2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 0 * C_faaDiBruno 1 +
        C_gaussianBumpEstimate 1 * C_faaDiBruno 0) ≤
        8 * ((1 / 6 : ℝ) * 81 * 27648 + 95 * 72) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ < (4194304 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ 22 := by norm_num
end Auto
