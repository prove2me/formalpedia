-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeSlotNat_encode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:58.636813+00:00
-- url     : https://prove2.me/submissions/8456ecde-036b-49bd-b735-376b545099a1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_eb.hex_50.Thm_Auto_aux_caseThree_scratch_caseThreeSlotIndex_encode

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ) (k : Fin 6) (e : Fin 2) (r : Fin 3) :
    scratch_caseThreeSlotNat γ i lamMinus lamPlus ((k.1 * 2 + e.1) * 3 + r.1) =
      scratch_caseThreeExactSlotOf (scratch_caseThreeLambda lamMinus lamPlus e)
        (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
          (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r := by
  unfold scratch_caseThreeSlotNat
  rw [scratch_caseThreeSlotIndex_encode]
end Auto.aux_caseThree
