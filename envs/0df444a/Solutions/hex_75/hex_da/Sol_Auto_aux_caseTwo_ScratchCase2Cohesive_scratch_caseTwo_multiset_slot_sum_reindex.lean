-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_multiset_slot_sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:26.772209+00:00
-- url     : https://prove2.me/submissions/f022eb6a-9246-4b3f-9ca3-04d3a0698b4d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_14.hex_e9.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwo_sum_range30_reindex
public import Theorems.hex_81.hex_e6.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_multiset_sum_eq_occurrence_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (j : ℤ) (v : RealPlane) :
    ((aux_hKernelGaussianMultiset γ i).map
      (fun q => ∑ r : Fin 5,
        scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j v r)).sum =
      ∑ b ∈ ScratchCase2Witness.caseTwoB,
        aux_kernelBracketProduct
          (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v := by
  classical
  rw [scratch_caseTwo_multiset_sum_eq_occurrence_sum]
  have hsum :
      (∑ k : Fin 6, ∑ r : Fin 5,
        scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i)
          (ScratchCase2Witness.caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) j v r) =
      ∑ k : Fin (aux_hKernelGaussianMultiset γ i).card, ∑ r : Fin 5,
        scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i)
          (ScratchCase2Witness.caseTwoOccurrence (aux_hKernelGaussianMultiset γ i) k) j v r := by
    let e : Fin 6 ≃ Fin (aux_hKernelGaussianMultiset γ i).card :=
      finCongr (aux_hKernelGaussianMultiset_card γ i).symm
    refine Fintype.sum_equiv e
      (fun k => ∑ r : Fin 5,
        scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i)
          (ScratchCase2Witness.caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) j v r)
      (fun k => ∑ r : Fin 5,
        scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i)
          (ScratchCase2Witness.caseTwoOccurrence (aux_hKernelGaussianMultiset γ i) k) j v r) ?_
    intro k
    simp [e]
  rw [← hsum]
  rw [ScratchCase2Witness.caseTwo_sum_range30_reindex γ i
    (scratch_caseTwoLambda γ ι i) (fun s => aux_kernelBracketProduct s j v)]
  simp only [scratch_caseTwoSlotTerm]
end Auto.aux_caseTwo.ScratchCase2Cohesive
