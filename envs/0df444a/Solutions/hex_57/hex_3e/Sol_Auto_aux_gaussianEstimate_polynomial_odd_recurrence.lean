-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_polynomial_odd_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:32:58.583576+00:00
-- url     : https://prove2.me/submissions/04783f65-d43a-4e7f-98bd-269d9b69d658

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6d.hex_74.Thm_Auto_aux_gaussianEstimate_polynomial_deriv
public import Theorems.hex_14.hex_ca.Thm_Auto_aux_gaussianEstimate_coeff_odd_zero
public import Theorems.hex_cb.hex_86.Thm_Auto_aux_gaussianEstimate_coeff_odd_succ
public import Theorems.hex_73.hex_b9.Thm_Auto_aux_gaussianEstimate_sum_range_odd_reindex

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (q : ℕ) (x : ℝ) :
    aux_gaussianEstimate_polynomial (2 * q + 1) x =
      deriv (aux_gaussianEstimate_polynomial (2 * q)) x +
        2 * Real.pi * x * aux_gaussianEstimate_polynomial (2 * q) x := by
  let A : ℕ → ℝ := fun j =>
    2 * Real.pi * x *
      (aux_gaussianEstimate_coeff (2 * q) j * x ^ (2 * q - 2 * j))
  let B : ℕ → ℝ := fun j =>
    aux_gaussianEstimate_coeff (2 * q + 1) j * x ^ (2 * q + 1 - 2 * j)
  let C : ℕ → ℝ := fun j =>
    aux_gaussianEstimate_coeff (2 * q) j * ((2 * q - 2 * j : ℕ) : ℝ) *
      x ^ (2 * q - 2 * j - 1)
  have hzero : B 0 = A 0 := by
    dsimp [A, B]
    rw [aux_gaussianEstimate_coeff_odd_zero]
    rw [show 2 * q + 1 = 2 * q + 1 by omega, pow_succ]
    ring
  have hinner : ∀ j : ℕ, j < q → B (j + 1) = A (j + 1) + C j := by
    intro j hj
    set d : ℕ := 2 * q - 2 * j
    have hB : 2 * q + 1 - 2 * (j + 1) = d - 1 := by
      dsimp [d]
      omega
    have hA : 2 * q - 2 * (j + 1) = d - 2 := by
      dsimp [d]
      omega
    have hC : 2 * q - 2 * j - 1 = d - 1 := by rfl
    dsimp [A, B, C]
    rw [aux_gaussianEstimate_coeff_odd_succ q j hj, hB, hA, hC]
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    ring
  have htop : C q = 0 := by
    dsimp [C]
    have hzero : 2 * q - 2 * q = 0 := by omega
    rw [hzero]
    ring
  have hsum := aux_gaussianEstimate_sum_range_odd_reindex q A B C hzero hinner htop
  have hA : (∑ j ∈ Finset.range (q + 1), A j) =
      2 * Real.pi * x * aux_gaussianEstimate_polynomial (2 * q) x := by
    dsimp [A, aux_gaussianEstimate_polynomial]
    simp only [Finset.sum_apply]
    rw [show (2 * q) / 2 + 1 = q + 1 by omega, ← Finset.mul_sum]
  have hC : (∑ j ∈ Finset.range (q + 1), C j) =
      deriv (aux_gaussianEstimate_polynomial (2 * q)) x := by
    rw [aux_gaussianEstimate_polynomial_deriv]
    rw [show (2 * q) / 2 + 1 = q + 1 by omega]
  calc
    aux_gaussianEstimate_polynomial (2 * q + 1) x =
        ∑ j ∈ Finset.range (q + 1), B j := by
      simp only [aux_gaussianEstimate_polynomial, Finset.sum_apply]
      dsimp [B]
      rw [show (2 * q + 1) / 2 + 1 = q + 1 by omega]
    _ = (∑ j ∈ Finset.range (q + 1), A j) + ∑ j ∈ Finset.range (q + 1), C j := hsum
    _ = deriv (aux_gaussianEstimate_polynomial (2 * q)) x +
        2 * Real.pi * x * aux_gaussianEstimate_polynomial (2 * q) x := by
      rw [hA, hC]
      ring
end Auto
