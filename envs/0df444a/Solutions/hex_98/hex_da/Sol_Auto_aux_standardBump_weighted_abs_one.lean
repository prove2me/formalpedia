-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_abs_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:59:08.393215+00:00
-- url     : https://prove2.me/submissions/b49e1ff3-a038-4ce0-83b7-b214e63a1c44

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b5.hex_3d.Thm_Auto_aux_standardBump_abs_le_threeInverse
public import Theorems.hex_2c.hex_ee.Thm_Auto_aux_standardBump_abs_le_threeHalves

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |x| * |standardBump x| ≤ 4 * (1 + x ^ 2)⁻¹ := by
  by_cases hx : |x| ≤ 1
  · have hbound := aux_standardBump_abs_le_threeHalves x
    have hweight : |x| * |standardBump x| ≤ 3 / 2 := by
      calc
        |x| * |standardBump x| ≤ 1 * (3 / 2) :=
          mul_le_mul hx hbound (abs_nonneg _) (by norm_num)
        _ = 3 / 2 := by ring
    have hxSq : x ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx
      simpa only [sq_abs, one_pow] using h
    have hden : 0 < 1 + x ^ 2 := by positivity
    rw [show 4 * (1 + x ^ 2)⁻¹ = 4 / (1 + x ^ 2) by rw [div_eq_mul_inv]]
    apply (le_div_iff₀ hden).2
    calc
      (|x| * |standardBump x|) * (1 + x ^ 2) ≤ (3 / 2) * 2 := by
        gcongr
        nlinarith
      _ ≤ 4 := by norm_num
  · have hx' : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hxpos : 0 < |x| := lt_of_lt_of_le (by norm_num) hx'
    have hxne : x ≠ 0 := abs_ne_zero.mp (ne_of_gt hxpos)
    have hraw := aux_standardBump_abs_le_threeInverse x hxne
    have hpi3 : 27 < Real.pi ^ 3 := by
      have hfactor : 0 < (Real.pi - 3) * (Real.pi ^ 2 + 3 * Real.pi + 9) := by
        apply mul_pos
        · linarith [Real.pi_gt_three]
        · positivity
      nlinarith
    have hxSq : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ hx'
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hpoly : 32 * (1 + x ^ 2) ≤ x ^ 2 * (Real.pi ^ 3 * 4) := by
      calc
        32 * (1 + x ^ 2) ≤ 32 * (2 * x ^ 2) := by
          gcongr
          nlinarith
        _ = 64 * x ^ 2 := by ring
        _ ≤ (4 * Real.pi ^ 3) * x ^ 2 := by
          gcongr
          nlinarith [hpi3]
        _ = x ^ 2 * (Real.pi ^ 3 * 4) := by ring
    have hcompare : |x| * (32 * (Real.pi * |x|)⁻¹ ^ 3) ≤ 4 / (1 + x ^ 2) := by
      apply (le_div_iff₀ hden).2
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hxpos]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hpoly
    calc
      |x| * |standardBump x| ≤ |x| * (32 * (Real.pi * |x|)⁻¹ ^ 3) :=
        mul_le_mul_of_nonneg_left hraw (abs_nonneg _)
      _ ≤ 4 / (1 + x ^ 2) := hcompare
      _ = 4 * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]
end Auto
