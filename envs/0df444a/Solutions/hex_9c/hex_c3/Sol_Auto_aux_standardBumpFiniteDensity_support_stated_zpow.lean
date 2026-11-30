-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_support_stated_zpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:10.919132+00:00
-- url     : https://prove2.me/submissions/c21d8d4c-ee3a-4a95-9750-04442b648e4c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a5.hex_88.Thm_Auto_aux_standardBumpTail_eq_zpow
public import Theorems.hex_61.hex_85.Thm_Auto_aux_standardBumpFiniteDensity_support_stated

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    Function.support (aux_standardBumpFiniteDensity n) ⊆
      Set.Icc (-1 + (2 : ℝ) ^ (-(n : ℤ) - 2))
        (1 - (2 : ℝ) ^ (-(n : ℤ) - 2)) := by
  simpa only [aux_standardBumpTail_eq_zpow] using
    aux_standardBumpFiniteDensity_support_stated n
end Auto
