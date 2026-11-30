-- Prove2me | solution 1 for Auto.aux_scaledIteratedDeriv_fourierPhase_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:34.798651+00:00
-- url     : https://prove2.me/submissions/a1e4cb2d-44a8-47d9-a18b-395edce2837f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_01.hex_d2.Thm_Auto_aux_iteratedDeriv_fourierPhase_sub_one
public import Theorems.hex_d3.hex_22.Thm_Auto_aux_norm_fourierPhase_sub_one_le
public import Theorems.hex_39.hex_1c.Thm_Auto_aux_norm_fourier_derivative_factor


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (xi y : ℝ)
    (hxi : |xi| ≤ 1) (hsmall : 2 * Real.pi * |y| ≤ 1) :
    (2 * Real.pi)⁻¹ ^ k *
        ‖iteratedDeriv k (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ ≤
      (2 * Real.pi)⁻¹ ^ k * (2 * Real.pi * |y|) := by
  let a : ℝ := 2 * Real.pi * |y|
  let q : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqle : q ≤ 1 := by
    dsimp [q]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by nlinarith [Real.pi_gt_three] : 0 < 2 * Real.pi)).2
    nlinarith [Real.pi_gt_three]
  have hpowq (n : ℕ) : q ^ n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n hn =>
        rw [pow_succ]
        calc
          q ^ n * q ≤ 1 * 1 := mul_le_mul hn hqle hq zero_le_one
          _ = 1 := by ring
  have hpowaone (n : ℕ) : a ^ n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n hn =>
        rw [pow_succ]
        calc
          a ^ n * a ≤ 1 * 1 := mul_le_mul hn hsmall ha zero_le_one
          _ = 1 := by ring
  have hpowa (n : ℕ) (hn : 1 ≤ n) : a ^ n ≤ a := by
    cases n with
    | zero => omega
    | succ n =>
        rw [pow_succ]
        calc
          a ^ n * a ≤ 1 * a := mul_le_mul_of_nonneg_right (hpowaone n) ha
          _ = a := by ring
  change q ^ k *
      ‖iteratedDeriv k (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ ≤ q ^ k * a
  cases k with
  | zero =>
      simp only [pow_zero, iteratedDeriv_zero, one_mul]
      calc
        ‖(Real.fourierChar (xi * y)).1 - 1‖ ≤ 2 * Real.pi * |xi| * |y| :=
          aux_norm_fourierPhase_sub_one_le xi y
        _ ≤ 2 * Real.pi * |y| := by
          have hnonneg : 0 ≤ 2 * Real.pi * |y| := by positivity
          nlinarith
        _ = a := rfl
  | succ k =>
      rw [aux_iteratedDeriv_fourierPhase_sub_one,
        if_neg (Nat.succ_ne_zero _), norm_mul, norm_pow]
      have hcoeff : ‖2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)‖ = a := by
        change ‖2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)‖ = 2 * Real.pi * |y|
        calc
          ‖2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)‖ =
              ‖-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ := (norm_neg _).symm
          _ = ‖-(2 * Real.pi * Complex.I * y)‖ := by congr 1
          _ = 2 * Real.pi * |y| := aux_norm_fourier_derivative_factor y
      have hchar : ‖(Real.fourierChar (xi * y)).1‖ = 1 := by
        rw [Real.fourierChar_apply]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hcoeff, hchar, mul_one]
      exact mul_le_mul_of_nonneg_left (hpowa (k + 1) (by omega)) (pow_nonneg hq _)
end Auto
