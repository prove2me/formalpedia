-- Prove2me | solution 1 for Auto.aux_scaledBracketBumpReal_exponent_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:05:59.887186+00:00
-- url     : https://prove2.me/submissions/6df407e6-4f0a-441b-b6be-6682e5a7db44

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
theorem _root_.solution (n N s x : ℝ) (hs : 0 < s)
    (hnN : n ≤ N) :
    scaledBracketBumpReal N s x ≤ scaledBracketBumpReal n s x := by
  unfold scaledBracketBumpReal
  apply mul_le_mul_of_nonneg_left
  · apply Real.rpow_le_rpow_of_exponent_le
    · linarith [abs_nonneg (s⁻¹ * x)]
    · linarith
  · exact inv_nonneg.mpr hs.le
end Auto
