-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:43:59.826049+00:00
-- url     : https://prove2.me/submissions/450705f3-0350-48de-9fd9-948ba31e21c1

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
theorem _root_.solution (s x : ℝ) :
    scaledBracketBumpReal 2 s x = scaledBracketBump 2 s x := by
  unfold scaledBracketBumpReal scaledBracketBump
  change s⁻¹ * (1 + |s⁻¹ * x|) ^ (-2 : ℝ) =
    s⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ (2 : ℕ)
  rw [Real.rpow_neg_ofNat]
  norm_num
end Auto
