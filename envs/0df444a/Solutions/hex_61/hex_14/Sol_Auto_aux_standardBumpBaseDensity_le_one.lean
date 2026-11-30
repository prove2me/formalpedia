-- Prove2me | solution 1 for Auto.aux_standardBumpBaseDensity_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:15:38.768447+00:00
-- url     : https://prove2.me/submissions/24f462da-566a-4d4a-b6a0-43ab8bfb5bff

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
theorem _root_.solution (t : ℝ) :
    aux_standardBumpBaseDensity t ≤ 1 := by
  by_cases ht : t ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4)
  · simp [aux_standardBumpBaseDensity, ht]
  · simp [aux_standardBumpBaseDensity, ht]
end Auto
