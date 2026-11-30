-- Prove2me | solution 1 for Auto.aux_rpow_neg_half_mul_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:29.726692+00:00
-- url     : https://prove2.me/submissions/50a6885c-cbae-4a75-80de-084c0b42ba28

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (g : ℝ) (hg : 0 < g) :
    g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]
  norm_num
end Auto
