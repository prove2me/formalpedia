-- Prove2me | solution 1 for Auto.lMultiplierAtScale_memDoubleSequence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:38.185551+00:00
-- url     : https://prove2.me/submissions/1ed18931-754f-42e5-b37e-22f88320c519

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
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
    {t : ℝ} (ht : 0 < t) :
    MemDoubleSequence γ.k (lMultiplierAtScale γ t) := by
  intro i j
  have hH : MemW0 (hMultiplier γ i j) := hMultiplier_memDoubleSequence γ i j
  have hphi : MemW0 (standardBumpRescale t) := aux_standardBumpRescale_memW0 ht
  have hconv := Auto.aux_memW0_convolutionAlong
    (hMultiplier γ i j) hH (standardBumpRescale t) hphi (1, 1)
  change MemW0 (fun v : RealPlane => ∫ p : ℝ,
    hMultiplier γ i j (v.1 - p, v.2 - p) * standardBumpRescale t p)
  convert hconv using 1
  funext v
  rcases v with ⟨v₁, v₂⟩
  simp [smul_eq_mul, sub_eq_add_neg]
end Auto
