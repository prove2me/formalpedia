-- Prove2me | solution 1 for Auto.aux_standardBumpBaseDensity_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:31:03.244975+00:00
-- url     : https://prove2.me/submissions/39bd14bc-dd9f-4ba7-ba29-4cd65e036e4e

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
theorem _root_.solution :
    ∫ t : ℝ, aux_standardBumpBaseDensity t = 3 / 2 := by
  change ∫ t : ℝ,
    Set.indicator (Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) (1 : ℝ → ℝ) t = 3 / 2
  rw [MeasureTheory.integral_indicator_one measurableSet_Icc,
    MeasureTheory.measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
  · norm_num
  · norm_num
end Auto
