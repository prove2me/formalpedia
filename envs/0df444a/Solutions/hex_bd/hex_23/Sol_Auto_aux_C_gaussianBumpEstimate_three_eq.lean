-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_three_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:34:41.277546+00:00
-- url     : https://prove2.me/submissions/3480696a-c8bd-413d-ad7c-0955eea31ab4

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
    C_gaussianBumpEstimate 3 = Real.exp Real.pi *
      (1 + 3 * Real.pi⁻¹ + 3 * (2 * Real.pi ^ 2)⁻¹ + (8 * Real.pi ^ 3)⁻¹) := by
  unfold C_gaussianBumpEstimate
  rw [← aux_gaussianBumpEstimate_qpow_eq_rpow 3]
  norm_num [C_gaussianEstimate, Finset.sum_range_succ]
  field_simp
  ring
end Auto
