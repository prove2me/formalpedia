-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_sharp_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:21.773949+00:00
-- url     : https://prove2.me/submissions/9a258ff2-46c3-43cf-8991-ab75299e18e2

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_85.hex_e0.Thm_Auto_aux_standardBumpFiniteDensity_four_deriv_bound
public import Theorems.hex_1a.hex_f7.Thm_Auto_aux_standardBumpFiniteDensity_four_second_deriv_bound
public import Theorems.hex_f2.hex_59.Thm_Auto_aux_standardBumpFiniteDensity_four_third_deriv_bound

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
    ‖iteratedDeriv 1 (aux_standardBumpFiniteDensity 4) x‖ ≤ 8 ∧
      ‖iteratedDeriv 2 (aux_standardBumpFiniteDensity 4) x‖ ≤ 128 ∧
        ‖iteratedDeriv 3 (aux_standardBumpFiniteDensity 4) x‖ ≤ 4096 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Real.norm_eq_abs] using
      aux_standardBumpFiniteDensity_four_deriv_bound x
  · simpa only [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_zero, Real.norm_eq_abs] using
      aux_standardBumpFiniteDensity_four_second_deriv_bound x
  · simpa only [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_zero, Real.norm_eq_abs] using
      aux_standardBumpFiniteDensity_four_third_deriv_bound x
end Auto
