-- Prove2me | solution 1 for Auto.nMultiplierFourScaleExponent_memIco
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:26:18.986488+00:00
-- url     : https://prove2.me/submissions/6c3b3780-408c-4db1-a3bc-9f5cf1882056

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
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) :
    nMultiplierFourScaleExponent γ ∈ Set.Ico (-1 : ℝ) 0 := by
  unfold nMultiplierFourScaleExponent
  split <;> norm_num
end Auto
