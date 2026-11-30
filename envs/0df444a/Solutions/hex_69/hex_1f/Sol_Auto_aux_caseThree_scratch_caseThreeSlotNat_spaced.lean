-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeSlotNat_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:48.381055+00:00
-- url     : https://prove2.me/submissions/3badb78e-c75d-41ed-a530-cfe0ceb36849

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_56.hex_23.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoOccurrence_mem
public import Theorems.hex_f2.hex_a4.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_spaced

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
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (hminus : SpacedSequence lamMinus) (hplus : SpacedSequence lamPlus) (b : ℕ) :
    ∀ r : Fin 2, SpacedSequence ((scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1 r) := by
  let e : Fin 2 := (scratch_caseThreeSlotIndex b).1.2
  have hlam : SpacedSequence (scratch_caseThreeLambda lamMinus lamPlus e) := by
    by_cases he : e = 0
    · simpa [scratch_caseThreeLambda, he] using hminus
    · simpa [scratch_caseThreeLambda, he] using hplus
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let k : Fin P.card := Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm
    (scratch_caseThreeSlotIndex b).1.1
  let q : SequencePair × Fin 2 := caseTwoOccurrence P k
  have hqmem : q ∈ P := caseTwoOccurrence_mem P k
  have hvalid := aux_hKernelGaussianMultiset_valid γ i q (by simpa [P] using hqmem)
  have hq : ∀ r : Fin 2, SpacedSequence (q.1 r) := by
    intro r
    fin_cases r
    · exact hvalid.1.1
    · exact hvalid.2.1
  have hslot := scratch_caseThreeExactSlotOf_spaced (scratch_caseThreeLambda lamMinus lamPlus e)
    hlam q hq (scratch_caseThreeSlotIndex b).2
  simpa [scratch_caseThreeSlotNat, e, P, k, q] using hslot
end Auto.aux_caseThree
