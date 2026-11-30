-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_eq_one_on_stated_zpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:13.574612+00:00
-- url     : https://prove2.me/submissions/7753c82b-a44d-445c-b4d2-f39248e57e6b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a5.hex_88.Thm_Auto_aux_standardBumpTail_eq_zpow
public import Theorems.hex_72.hex_13.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on_stated

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ) - (2 : ℝ) ^ (-(n : ℤ) - 2))
      (1 / 2 + (2 : ℝ) ^ (-(n : ℤ) - 2))) :
    aux_standardBumpFiniteDensity n x = 1 := by
  apply aux_standardBumpFiniteDensity_eq_one_on_stated n x
  simpa only [aux_standardBumpTail_eq_zpow] using hx
end Auto
