-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_eq_one_on_stated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:37:29.043168+00:00
-- url     : https://prove2.me/submissions/b1f9f9b3-a5ae-413c-9457-4f0f38ba79c7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3b.hex_b2.Thm_Auto_aux_standardBumpRadiusSum_formula
public import Theorems.hex_4d.hex_b3.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on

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
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ) - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)
      (1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)) :
    aux_standardBumpFiniteDensity n x = 1 := by
  apply aux_standardBumpFiniteDensity_eq_one_on n x
  rw [aux_standardBumpRadiusSum_formula]
  constructor <;> linarith [hx.1, hx.2]
end Auto
