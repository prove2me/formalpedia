-- Prove2me | solution 1 for Auto.constantSecondGaussianEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:41:58.37092+00:00
-- url     : https://prove2.me/submissions/cecc3f28-9d3f-4ca5-ba18-cbf6244ae3f7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d0.hex_2e.Thm_Auto_aux_C_secondGaussianEstimate_bound
public import Theorems.hex_fe.hex_ed.Thm_Auto_aux_C_secondGaussianEstimate_zero_lt
public import Theorems.hex_ab.hex_3d.Thm_Auto_aux_C_secondGaussianEstimate_one_lt
public import Theorems.hex_32.hex_04.Thm_Auto_aux_C_secondGaussianEstimate_two_lt
public import Theorems.hex_f7.hex_cb.Thm_Auto_aux_C_secondGaussianEstimate_three_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_secondGaussianEstimate N ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) ∧
      C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 ∧ C_secondGaussianEstimate 1 < (2 : ℝ) ^ 22 ∧
        C_secondGaussianEstimate 2 < (2 : ℝ) ^ 38 ∧ C_secondGaussianEstimate 3 < (2 : ℝ) ^ 60 := by
  exact ⟨aux_C_secondGaussianEstimate_bound N, aux_C_secondGaussianEstimate_zero_lt,
    aux_C_secondGaussianEstimate_one_lt, aux_C_secondGaussianEstimate_two_lt,
    aux_C_secondGaussianEstimate_three_lt⟩
end Auto
