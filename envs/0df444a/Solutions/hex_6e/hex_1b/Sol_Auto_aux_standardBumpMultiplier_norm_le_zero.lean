-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_norm_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:22.301065+00:00
-- url     : https://prove2.me/submissions/61de6071-4d22-4396-b917-5bffdadce555

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (xi : ℝ) (hxi : |xi| ≤ 1) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * (xi : ℂ)) ^ m‖ ≤ (2 : ℝ) ^ (3 * m) := by
  rw [norm_pow]
  have hfac : ‖2 * (Real.pi : ℂ) * Complex.I * (xi : ℂ)‖ = 2 * Real.pi * |xi| := by
    rw [norm_mul, norm_mul, norm_mul]
    norm_num [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hfac]
  have hpi : 2 * Real.pi ≤ (2 : ℝ) ^ 3 := by
    norm_num
    linarith [Real.pi_lt_four]
  calc
    (2 * Real.pi * |xi|) ^ m ≤ ((2 : ℝ) ^ 3 * 1) ^ m := by
      gcongr
    _ = (2 : ℝ) ^ (3 * m) := by rw [mul_one, ← pow_mul]
end Auto
