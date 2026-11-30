-- Prove2me | solution 1 for Auto.aux_gaussianWeightMoment_half_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:56:14.123914+00:00
-- url     : https://prove2.me/submissions/533166b7-3034-41f8-84e8-189ceeaa3457

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    Real.rpow 2 (-(1 / 2 : ℝ)) ≤ (17 / 24 : ℝ) := by
  change (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (17 / 24 : ℝ)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.sqrt_eq_rpow]
  apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
end Auto
