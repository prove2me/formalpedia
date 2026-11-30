-- Prove2me | solution 1 for Auto.aux_standardBumpComplexIntervalIndicator_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:46.950892+00:00
-- url     : https://prove2.me/submissions/7a01d230-9766-4caa-a402-a68454a30c0c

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
theorem _root_.solution (r x : ℝ) :
    (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) •
      aux_standardBumpComplexIntervalIndicator r v) =
    Set.indicator (Set.Icc (-r) r)
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I)) := by
  funext v
  simp [aux_standardBumpComplexIntervalIndicator, Set.indicator_apply]
end Auto
