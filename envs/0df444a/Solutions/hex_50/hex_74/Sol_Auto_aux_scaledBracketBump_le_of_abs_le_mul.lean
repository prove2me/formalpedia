-- Prove2me | solution 1 for Auto.aux_scaledBracketBump_le_of_abs_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:38.694238+00:00
-- url     : https://prove2.me/submissions/18021ae0-79b6-4cd1-b66a-472f815a8e8e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c8.hex_57.Thm_Auto_aux_compareBracketsNat
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {A s u w : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hA : 0 < A) (h : |w| ≤ A * |u|) :
    scaledBracketBump N s u ≤
      max (A ^ N) (A⁻¹ ^ N) * scaledBracketBump N s w := by
  by_cases hAone : 1 ≤ A
  · have hcomp := aux_compareBracketsNat (x := u) (y := w) N hs hN
      (by norm_num : 0 < (1 : ℝ)) hAone hAone (by simpa using h)
    have hmul := mul_le_mul_of_nonneg_left hcomp (pow_nonneg hA.le N)
    have hEq : A ^ N * (A⁻¹ ^ N * scaledBracketBump N s u) =
        scaledBracketBump N s u := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hA), one_pow, one_mul]
    rw [hEq] at hmul
    calc
      scaledBracketBump N s u ≤ A ^ N * scaledBracketBump N s w := by
        simpa [one_mul] using hmul
      _ ≤ max (A ^ N) (A⁻¹ ^ N) * scaledBracketBump N s w := by
        apply mul_le_mul_of_nonneg_right (le_max_left _ _)
        exact aux_scaledBracketBump_nonneg N hs w
  · have hAone' : A ≤ 1 := le_of_not_ge hAone
    have hcond : A * |w| ≤ 1 * |u| := by
      calc
        A * |w| ≤ A * (A * |u|) :=
          mul_le_mul_of_nonneg_left h hA.le
        _ = A ^ 2 * |u| := by ring
        _ ≤ 1 * |u| := by
          gcongr
          nlinarith
    have hcomp := aux_compareBracketsNat (x := u) (y := w) N hs hN hA hAone'
      (by norm_num : 1 ≤ (1 : ℝ)) hcond
    calc
      scaledBracketBump N s u ≤ A⁻¹ ^ N * scaledBracketBump N s w := by
        simpa using hcomp
      _ ≤ max (A ^ N) (A⁻¹ ^ N) * scaledBracketBump N s w := by
        apply mul_le_mul_of_nonneg_right (le_max_right _ _)
        exact aux_scaledBracketBump_nonneg N hs w
end Auto
