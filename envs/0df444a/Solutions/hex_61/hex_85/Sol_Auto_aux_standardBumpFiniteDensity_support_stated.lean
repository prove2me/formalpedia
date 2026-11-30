-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_support_stated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:36:45.868249+00:00
-- url     : https://prove2.me/submissions/e6a7e57d-44da-4ab7-826d-35f4a1e07887

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3b.hex_b2.Thm_Auto_aux_standardBumpRadiusSum_formula
public import Theorems.hex_3c.hex_25.Thm_Auto_aux_standardBumpFiniteDensity_support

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
      Set.Icc (-1 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)
        (1 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  intro x hx
  have h := aux_standardBumpFiniteDensity_support n hx
  rw [aux_standardBumpRadiusSum_formula] at h
  constructor <;> linarith [h.1, h.2]
end Auto
