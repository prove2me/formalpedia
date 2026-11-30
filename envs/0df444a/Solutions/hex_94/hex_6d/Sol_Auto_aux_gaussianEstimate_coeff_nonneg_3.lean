-- Prove2me | solution 3 for Auto.aux_gaussianEstimate_coeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:52:12.992297+00:00
-- url     : https://prove2.me/submissions/5b9517e4-a9a3-4dee-8535-10da798a9c01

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

theorem solution (n l : ℕ) :
    0 ≤ aux_gaussianEstimate_coeff n l := by
  unfold aux_gaussianEstimate_coeff
  have := Real.pi_pos
  positivity

