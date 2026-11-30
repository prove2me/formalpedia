-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:17:20.998092+00:00
-- url     : https://prove2.me/submissions/fa6169a1-0287-454b-a031-838b1f7cb2db

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) : 0 ≤ C_faaDiBruno N := by
  rw [C_faaDiBruno]
  split_ifs with hN
  · exact mul_nonneg (mul_nonneg (by positivity) (aux_C_derivativeEstimateForG_nonneg 0))
      (aux_C_gaussianBumpDecay_nonneg 0 2)
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro c _
    apply mul_nonneg (aux_C_derivativeEstimateForG_nonneg c.length)
    apply Finset.prod_nonneg
    intro j _
    exact aux_C_gaussianBumpDecay_nonneg (c.partSize j) (N + 2)
end Auto
