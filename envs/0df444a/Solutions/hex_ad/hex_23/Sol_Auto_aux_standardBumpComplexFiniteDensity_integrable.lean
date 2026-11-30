-- Prove2me | solution 1 for Auto.aux_standardBumpComplexFiniteDensity_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:32:12.646021+00:00
-- url     : https://prove2.me/submissions/ab19b6de-b50d-4585-b2bd-cba38299af8f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_36.hex_32.Thm_Auto_aux_standardBumpComplexIntervalIndicator_integrable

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
    Integrable (aux_standardBumpComplexFiniteDensity n) := by
  induction n with
  | zero => exact aux_standardBumpComplexIntervalIndicator_integrable _
  | succ n ih =>
      rw [aux_standardBumpComplexFiniteDensity]
      exact ih.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
        ((aux_standardBumpComplexIntervalIndicator_integrable _).const_mul _)
end Auto
