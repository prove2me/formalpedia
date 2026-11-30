-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:14.442152+00:00
-- url     : https://prove2.me/submissions/4ef2fdff-e424-489e-962a-91edd5543708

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
theorem _root_.solution (N : ℕ) :
    0 ≤ C_gaussianBumpEstimate N := by
  unfold C_gaussianBumpEstimate
  apply mul_nonneg
  · exact Real.rpow_nonneg (by positivity) _
  · apply Finset.sum_nonneg
    intro l _
    apply mul_nonneg
    · positivity
    · unfold C_gaussianEstimate
      apply mul_nonneg (le_of_lt (Real.exp_pos _))
      apply Finset.sum_nonneg
      intro m _
      apply mul_nonneg
      · apply mul_nonneg
        · apply div_nonneg <;> positivity
        · positivity
      · positivity
end Auto
