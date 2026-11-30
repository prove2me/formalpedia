-- Prove2me | solution 1 for Auto.nKernelWellDefinedness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:56:33.258814+00:00
-- url     : https://prove2.me/submissions/48cdefb5-901f-4d56-806d-b23be37bf735

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) :
    MemDoubleSequence γ.k (nMultiplier γ hkn ι) := by
  intro i j
  have hconv := Auto.aux_memW0_convolutionAlong
    (hMultiplier γ i j) (hMultiplier_memDoubleSequence γ i j)
    (nMultiplierRho γ hkn ι i j) (nMultiplierRho_memW0 γ hkn ι i j) (1, 1)
  unfold nMultiplier
  convert hconv using 1
  funext v
  rcases v with ⟨v₁, v₂⟩
  simp [smul_eq_mul, sub_eq_add_neg]
end Auto
