-- Prove2me | solution 1 for Auto.aux_standardBumpRadiusSum_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:13:04.300013+00:00
-- url     : https://prove2.me/submissions/1ce15ba1-48a0-442b-995f-4cd23f6efb28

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
theorem _root_.solution (n : ℕ) :
    aux_standardBumpRadiusSum (n + 1) =
      aux_standardBumpRadiusSum n + aux_standardBumpRadius n := by
  simp [aux_standardBumpRadiusSum, Finset.sum_range_succ]
end Auto
