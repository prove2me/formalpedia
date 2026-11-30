-- Prove2me | solution 1 for Auto.hilbertKernel_eq_sum_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:59:00.19013+00:00
-- url     : https://prove2.me/submissions/6b61fda1-ccd5-4700-b366-2684b144dae9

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
    (hilbertKernel N θ : ℂ) = I * ∑ n ∈ Finset.Ico 1 N, (e (n * θ) - e (-(n * θ))) := by
  have hsin : ∀ n : ℕ, e (n * θ) - e (-(n * θ))
      = 2 * I * (Real.sin (2 * π * n * θ) : ℂ) := by
    intro n
    have h1 : e (n * θ) = Complex.exp ((2 * π * n * θ : ℝ) * I) := by
      rw [e]; congr 1; push_cast; ring
    have h2 : e (-(n * θ)) = Complex.exp ((-(2 * π * n * θ) : ℝ) * I) := by
      rw [e]; congr 1; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hI : (I : ℂ) * (2 * I) = -2 := by
    rw [show (I : ℂ) * (2 * I) = 2 * (I * I) by ring, Complex.I_mul_I]; ring
  have hsum : ∑ n ∈ Finset.Ico 1 N, (e (n * θ) - e (-(n * θ)))
      = 2 * I * ∑ n ∈ Finset.Ico 1 N, (Real.sin (2 * π * n * θ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hsin n
  rw [hsum, ← mul_assoc, hI, hilbertKernel]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_ofNat]
end Auto
