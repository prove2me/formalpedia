-- Prove2me | solution 1 for Auto.hilbertKernel_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:59:01.952194+00:00
-- url     : https://prove2.me/submissions/4233d9b9-02c5-4388-9d56-c451bce9d03a

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) (θ : ℝ) :
    hilbertKernel N (1 - θ) = -hilbertKernel N θ := by
  have h : ∀ n : ℕ, Real.sin (2 * π * n * (1 - θ)) = -Real.sin (2 * π * n * θ) := by
    intro n
    have h1 : 2 * π * n * (1 - θ) = n * (2 * π) - 2 * π * n * θ := by ring
    rw [h1, Real.sin_nat_mul_two_pi_sub]
  unfold hilbertKernel
  simp only [h, Finset.sum_neg_distrib, mul_neg]
end Auto
