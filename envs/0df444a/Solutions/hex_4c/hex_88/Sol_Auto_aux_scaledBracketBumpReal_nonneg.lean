-- Prove2me | solution 1 for Auto.aux_scaledBracketBumpReal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:07.861772+00:00
-- url     : https://prove2.me/submissions/5bd56309-0857-4442-8624-bf2ed0d87e44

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
theorem _root_.solution (n s x : ℝ) (hs : 0 < s) :
    0 ≤ scaledBracketBumpReal n s x := by
  unfold scaledBracketBumpReal
  exact mul_nonneg (inv_nonneg.mpr hs.le) (Real.rpow_nonneg (by positivity) _)
end Auto
