-- Prove2me | solution 1 for Auto.sigmaMultiplier_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:22.03626+00:00
-- url     : https://prove2.me/submissions/96085540-9b8f-4038-a838-c1fc64930315

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    MemW0 (sigmaMultiplier γ ι i j) := by
  unfold sigmaMultiplier
  split_ifs with hzero hpositive
  · exact squareRootGaussianDifference_memW0 _ j
  · exact squareRootGaussianDifference_memW0 _ j
  · exact squareRootGaussianDifference_memW0 _ j
end Auto
