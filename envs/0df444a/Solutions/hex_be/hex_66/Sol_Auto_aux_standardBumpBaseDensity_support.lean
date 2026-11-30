-- Prove2me | solution 1 for Auto.aux_standardBumpBaseDensity_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:45.03263+00:00
-- url     : https://prove2.me/submissions/737a5c97-d877-45d9-8136-d30a760601f1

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
theorem _root_.solution :
    Function.support aux_standardBumpBaseDensity ⊆
      Set.Icc (-(3 / 4 : ℝ)) (3 / 4) := by
  intro t ht
  by_contra htr
  change aux_standardBumpBaseDensity t ≠ 0 at ht
  simp only [aux_standardBumpBaseDensity, Set.indicator_apply, if_neg htr] at ht
  exact ht rfl
end Auto
