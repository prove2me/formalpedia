-- Prove2me | solution 1 for Auto.aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:31.517123+00:00
-- url     : https://prove2.me/submissions/00f42396-3b13-4b2c-bb52-9e3704857d6b

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1a.hex_aa.Thm_Auto_aux_squareRootGaussianDifference_eq_diagonalSquareRoot

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (x : ℝ) :
    deriv (squareRootGaussianDifference a ha j) x =
      deriv (diagonalSquareRoot (a (j - 1)) (a j)) x := by
  congr 1
  funext y
  exact aux_squareRootGaussianDifference_eq_diagonalSquareRoot ha j y
end Auto
