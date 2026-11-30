-- Prove2me | solution 1 for Auto.aux_constantDiagonalSquareRoot_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:20.250915+00:00
-- url     : https://prove2.me/submissions/9b737fdf-01cf-44db-accc-a78ccbc43b7e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_ca.hex_9e.Thm_Auto_aux_constantDiagonalSquareRoot_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_diagonalSquareRoot 2 < 2 ^ 13 := by
  rw [aux_constantDiagonalSquareRoot_two]
  have hsqrt : Real.sqrt (2 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg (2 : ℝ)]
  nlinarith
end Auto
