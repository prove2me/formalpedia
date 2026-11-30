-- Prove2me | solution 1 for Auto.aux_standardBumpComplexIntervalDensity_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:32:33.440346+00:00
-- url     : https://prove2.me/submissions/8562039a-63df-40fd-a028-69153e7981c8

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r t : ℝ) :
    (2 * r : ℂ)⁻¹ * aux_standardBumpComplexIntervalIndicator r t =
      (aux_standardBumpIntervalDensity r t : ℂ) := by
  by_cases ht : t ∈ Set.Icc (-r) r <;>
    simp [aux_standardBumpComplexIntervalIndicator, aux_standardBumpIntervalDensity, ht,
      Complex.ofReal_mul, Complex.ofReal_inv]
end Auto
