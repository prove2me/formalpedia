-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_three_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:25:03.98701+00:00
-- url     : https://prove2.me/submissions/5b4d4678-2ce1-4423-a496-2c910cff3346

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f4.hex_1e.Thm_Auto_aux_C_secondGaussianEstimate_eq_q_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_secondGaussianEstimate 3 =
    8 * ((((2 * Real.pi)⁻¹) ^ 3 * C_gaussianBumpEstimate 0 * C_faaDiBruno 3) +
      (3 * ((2 * Real.pi)⁻¹) ^ 2 * C_gaussianBumpEstimate 1 * C_faaDiBruno 2) +
      (3 * (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1) +
      (C_gaussianBumpEstimate 3 * C_faaDiBruno 0)) := by
  rw [aux_C_secondGaussianEstimate_eq_q_sum]
  norm_num [Finset.sum_range_succ]
end Auto
