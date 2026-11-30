-- Prove2me | solution 1 for Auto.aux_standardBumpBaseDensity_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:29.951911+00:00
-- url     : https://prove2.me/submissions/afc16023-6355-4ca6-a6eb-993308f36bb8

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
theorem _root_.solution (x : ℝ) :
    aux_standardBumpBaseDensity (-x) = aux_standardBumpBaseDensity x := by
  have hmem : -x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) ↔
      x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) := by
    constructor <;> rintro ⟨hx1, hx2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) <;>
    simp [aux_standardBumpBaseDensity, hx, hmem]
end Auto
