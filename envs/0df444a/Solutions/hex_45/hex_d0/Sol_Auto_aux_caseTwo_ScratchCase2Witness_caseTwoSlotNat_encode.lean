-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotNat_encode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:44.573677+00:00
-- url     : https://prove2.me/submissions/3823020b-9288-442f-b7c2-60733a2f7059

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_99.hex_6f.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotIndex_encode

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Witness
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (k : Fin 6) (r : Fin 5) :
    caseTwoSlotNat γ i lam (k.1 * 5 + r.1) =
      caseTwoExactSlotOf lam
        (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
          (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r := by
  unfold caseTwoSlotNat
  rw [caseTwoSlotIndex_encode]
end Auto.aux_caseTwo.ScratchCase2Witness
