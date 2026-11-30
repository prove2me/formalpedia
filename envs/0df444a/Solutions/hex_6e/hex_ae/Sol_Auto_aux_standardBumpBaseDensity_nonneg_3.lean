-- Prove2me | solution 3 for Auto.aux_standardBumpBaseDensity_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:52:10.993152+00:00
-- url     : https://prove2.me/submissions/8091bf3c-4711-467b-8fa0-40259d0e4242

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

theorem solution (t : ℝ) :
    0 ≤ aux_standardBumpBaseDensity t := by
  unfold aux_standardBumpBaseDensity
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) t

