-- Prove2me | solution 1 for Auto.caseOneSlotNat_encode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:27.152246+00:00
-- url     : https://prove2.me/submissions/059979ae-8f30-49f5-be93-86bc7e012719

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f0.hex_75.Thm_Auto_caseOneSlotIndex_encode

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (k : Fin 6) (r : Fin 5) :
    caseOneSlotNat γ ι i (k.1 * 5 + r.1) =
      caseOneExactSlotOf (caseOneLambda γ ι i)
        (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
          (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r := by
  unfold caseOneSlotNat
  rw [caseOneSlotIndex_encode]
end Auto
