-- Prove2me | solution 2 for Auto.aux_standardBumpIntervalDensity_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:01:46.420623+00:00
-- url     : https://prove2.me/submissions/38875366-fdd3-41ee-8587-43048d1109d8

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
theorem _root_.solution (r : ℝ) (hr : 0 < r) :
    ∫ t : ℝ, aux_standardBumpIntervalDensity r t = 1 := by
  change ∫ t : ℝ, (2 * r)⁻¹ *
    Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => 1) t = 1
  rw [MeasureTheory.integral_const_mul]
  change (2 * r)⁻¹ * ∫ t : ℝ,
    Set.indicator (Set.Icc (-r) r) (1 : ℝ → ℝ) t = 1
  rw [MeasureTheory.integral_indicator_one measurableSet_Icc,
    MeasureTheory.measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
  · field_simp
    norm_num
  · linarith
end Auto
