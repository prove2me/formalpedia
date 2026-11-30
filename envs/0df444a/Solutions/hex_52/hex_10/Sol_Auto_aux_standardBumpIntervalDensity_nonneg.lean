-- Prove2me | solution 1 for Auto.aux_standardBumpIntervalDensity_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:39.799116+00:00
-- url     : https://prove2.me/submissions/e8e0c9b7-dc62-4b5b-8d7c-fe06a20f91bc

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
theorem _root_.solution (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    0 ≤ aux_standardBumpIntervalDensity r t := by
  simp only [aux_standardBumpIntervalDensity]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
end Auto
