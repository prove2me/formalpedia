-- Prove2me | solution 2 for Auto.aux_gaussianEstimate_coeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:24:38.257174+00:00
-- url     : https://prove2.me/submissions/386c4389-8c4e-4228-8b17-e231dd867ebf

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
theorem _root_.solution (n l : ℕ) :
    0 ≤ aux_gaussianEstimate_coeff n l := by
  unfold aux_gaussianEstimate_coeff
  positivity
end Auto
