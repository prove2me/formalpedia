-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:14.057873+00:00
-- url     : https://prove2.me/submissions/e5691b54-a4e4-4833-8f9a-ceec90d146ae

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8e.hex_c6.Thm_Auto_aux_gaussianBumpEstimate_qpow_eq_rpow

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
    C_gaussianBumpEstimate 2 = Real.exp Real.pi *
      (1 + 3 * (2 * Real.pi)⁻¹ + (4 * Real.pi ^ 2)⁻¹) := by
  unfold C_gaussianBumpEstimate
  rw [← aux_gaussianBumpEstimate_qpow_eq_rpow 2]
  norm_num [C_gaussianEstimate, Finset.sum_range_succ]
  field_simp
  ring
end Auto
