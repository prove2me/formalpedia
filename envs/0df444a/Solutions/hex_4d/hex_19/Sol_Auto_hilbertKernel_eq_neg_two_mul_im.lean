-- Prove2me | solution 1 for Auto.hilbertKernel_eq_neg_two_mul_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:39.373461+00:00
-- url     : https://prove2.me/submissions/2fdd0049-40de-45e8-a97c-eb1ea877ebaa

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) (θ : ℝ) :
    hilbertKernel N θ = -2 * (∑ n ∈ Finset.Ico 1 N, e (n * θ)).im := by
  unfold hilbertKernel
  rw [Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [e, show (2 : ℂ) * ↑π * I * ((n : ℝ) * θ : ℝ) = ((2 * π * n * θ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im]
end Auto
