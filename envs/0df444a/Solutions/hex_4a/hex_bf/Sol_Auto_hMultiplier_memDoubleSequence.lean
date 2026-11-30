-- Prove2me | solution 1 for Auto.hMultiplier_memDoubleSequence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:04:31.376226+00:00
-- url     : https://prove2.me/submissions/9652c0d4-e41c-4875-8e70-759367fa50be

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c8.hex_b5.Thm_Auto_sMultiplier_memW0
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_4d.hex_89.Thm_Auto_aux_gaussianDifference_mem
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (hMultiplier γ) := by
  intro i j
  change MemW0 (fun v : RealPlane =>
    sMultiplier γ i j v.1 * sMultiplier γ i j v.2 - gaussianDifference γ i j v)
  exact Auto.aux_memW0_sub
    ((sMultiplier_memW0 γ i j).aux_mul_prod (sMultiplier_memW0 γ i j))
    (aux_gaussianDifference_mem γ i j)
end Auto
