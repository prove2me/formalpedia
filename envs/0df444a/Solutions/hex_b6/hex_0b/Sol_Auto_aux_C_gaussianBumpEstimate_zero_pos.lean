-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_zero_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:36:21.533693+00:00
-- url     : https://prove2.me/submissions/0f2e9abc-ba68-46e0-b5d6-bb2e22ee2597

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
theorem _root_.solution : 0 < C_gaussianBumpEstimate 0 := by
  norm_num [C_gaussianBumpEstimate, C_gaussianEstimate]
  exact Real.exp_pos _
end Auto
