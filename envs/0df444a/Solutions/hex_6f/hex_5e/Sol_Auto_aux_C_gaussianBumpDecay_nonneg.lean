-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:11.880183+00:00
-- url     : https://prove2.me/submissions/1115aa77-7e1c-4451-aa57-b0bcdfb9d490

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
theorem _root_.solution (m N : ℕ) :
    0 ≤ C_gaussianBumpDecay m N := by
  unfold C_gaussianBumpDecay
  apply mul_nonneg <;> exact Real.rpow_nonneg (by positivity) _
end Auto
