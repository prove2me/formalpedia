-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoExactSlotOf_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:52:29.774367+00:00
-- url     : https://prove2.me/submissions/5ba4a43d-fa9c-42e2-9744-6dd965a8dee0

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_64.hex_58.Thm_Auto_max_mem_A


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
theorem _root_.solution (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (r : Fin 5) :
    ∀ s : Fin 2, SpacedSequence ((caseTwoExactSlotOf lam q r).1 s) := by
  by_cases hqu : q.2 = 0
  · by_cases hr0 : r = 0
    · intro s
      fin_cases s
      · simpa [caseTwoExactSlotOf, hqu, hr0, aux_sequencePairOf] using hq 0
      · simp only [caseTwoExactSlotOf, dif_pos hqu, if_pos hr0, aux_sequencePairOf]
        change SpacedSequence (caseTwoLambdaMaxScale lam q)
        unfold caseTwoLambdaMaxScale
        exact max_mem_A hlam (hq 1)
    · by_cases hr1 : r = 1
      · intro s
        fin_cases s
        · simpa [caseTwoExactSlotOf, hqu, hr0, hr1, aux_sequencePairOf] using hlam
        · simp only [caseTwoExactSlotOf, dif_pos hqu, if_neg hr0, if_pos hr1,
            aux_sequencePairOf]
          change SpacedSequence (caseTwoMaxScale q)
          unfold caseTwoMaxScale
          exact max_mem_A (hq 0) (hq 1)
      · by_cases hr2 : r = 2
        · intro s
          fin_cases s
          · simpa [caseTwoExactSlotOf, hqu, hr0, hr1, hr2, aux_sequencePairOf] using hlam
          · simp only [caseTwoExactSlotOf, dif_pos hqu, if_neg hr0, if_neg hr1,
              if_pos hr2, aux_sequencePairOf]
            change SpacedSequence (caseTwoMaxScale q)
            unfold caseTwoMaxScale
            exact max_mem_A (hq 0) (hq 1)
        · simpa [caseTwoExactSlotOf, hqu, hr0, hr1, hr2] using hq
  · simpa [caseTwoExactSlotOf, hqu] using hq
end Auto.aux_caseTwo.ScratchCase2Witness
