-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_coeff_even_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:27:07.970406+00:00
-- url     : https://prove2.me/submissions/ab52c5c8-796f-43f5-b4af-072a6521a832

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
theorem _root_.solution (q j : ℕ) (hj : j < q) :
    aux_gaussianEstimate_coeff (2 * q + 2) (j + 1) =
      2 * Real.pi * aux_gaussianEstimate_coeff (2 * q + 1) (j + 1) +
        aux_gaussianEstimate_coeff (2 * q + 1) j * ((2 * q + 1 - 2 * j : ℕ) : ℝ) := by
  set d : ℕ := 2 * q + 1 - 2 * j
  have hd2 : 2 ≤ d := by
    dsimp [d]
    omega
  have hd1 : 1 ≤ d := by omega
  have hsubL : 2 * q + 2 - 2 * (j + 1) = d - 1 := by
    dsimp [d]
    omega
  have hsubF : 2 * q + 1 - 2 * (j + 1) = d - 2 := by
    dsimp [d]
    omega
  have hpowL : 2 * q + 2 - (j + 1) = 2 * q + 1 - j := by omega
  have hpowF : 2 * q + 1 - (j + 1) = 2 * q - j := by omega
  have hjfac : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  have hdfac : d.factorial = d * (d - 1).factorial := by
    calc
      d.factorial = ((d - 1) + 1).factorial := by rw [Nat.sub_add_cancel hd1]
      _ = ((d - 1) + 1) * (d - 1).factorial := Nat.factorial_succ _
      _ = d * (d - 1).factorial := by rw [Nat.sub_add_cancel hd1]
  have hd1fac : (d - 1).factorial = (d - 1) * (d - 2).factorial := by
    rw [show d - 1 = (d - 2) + 1 by omega, Nat.factorial_succ]
  have hnfact : (2 * q + 2).factorial =
      (2 * q + 2) * (2 * q + 1).factorial := by
    rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.factorial_succ]
  simp only [aux_gaussianEstimate_coeff]
  rw [hsubL, hsubF, hpowL, hpowF, hjfac, hdfac, hd1fac, hnfact]
  push_cast
  have hpow2L : (2 : ℝ) ^ (d - 1) = 2 ^ (d - 2) * 2 := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  have hpow2D : (2 : ℝ) ^ d = 2 ^ (d - 2) * 4 := by
    rw [show d = (d - 2) + 2 by omega, pow_add]
    norm_num
  have hpowPiL : Real.pi ^ (2 * q + 1 - j) =
      Real.pi ^ (2 * q - j) * Real.pi := by
    calc
      Real.pi ^ (2 * q + 1 - j) = Real.pi ^ ((2 * q - j) + 1) := by
        congr 1
        omega
      _ = Real.pi ^ (2 * q - j) * Real.pi := pow_succ _ _
  rw [hpow2L, hpow2D, hpowPiL]
  have hdcast : (d : ℝ) = 2 * q + 1 - 2 * j := by
    dsimp [d]
    have h2j : 2 * j ≤ 2 * q + 1 := by omega
    rw [Nat.cast_sub h2j]
    push_cast
    ring
  have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_iff_lt.mpr hd2)
  have hd1cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd1]
    norm_num
  field_simp [hd1ne]
  rw [hd1cast, hdcast]
  ring
end Auto
