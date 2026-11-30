-- Prove2me | solution 1 for Auto.caseOneExactSlotOf_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:07.231005+00:00
-- url     : https://prove2.me/submissions/482f32fa-f48b-4f2b-b4b3-d304424ec213

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_be.hex_2a.Thm_Auto_caseOneExactM1Scale_spaced
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) (r : Fin 5) :
    ∀ s : Fin 2, SpacedSequence ((caseOneExactSlotOf lam q r).1 s) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  by_cases hr0 : r = 0
  · intro s
    fin_cases s
    · simpa [caseOneExactSlotOf, hr0, aux_sequencePairOf] using
        smul_mem_A hlam hsqrt
    · simpa [caseOneExactSlotOf, hr0, aux_sequencePairOf] using
        caseOneExactM1Scale_spaced q hq
  by_cases hu : q.2 = 0
  · simp only [caseOneExactSlotOf, if_neg hr0, if_pos hu]
    by_cases hr1 : r = 1
    · intro s
      fin_cases s
      · simpa [hr1, aux_sequencePairOf] using smul_mem_A (hq 0) hsqrt
      · simpa [hr1, aux_sequencePairOf] using hlam
    by_cases hr2 : r = 2
    · intro s
      fin_cases s
      · simpa [hr1, hr2, aux_sequencePairOf] using hlam
      · simpa [hr1, hr2, aux_sequencePairOf] using smul_mem_A (hq 1) hsqrt
    by_cases hr3 : r = 3
    · intro s
      fin_cases s
      · simpa [hr1, hr2, hr3, aux_sequencePairOf] using hlam
      · simpa [hr1, hr2, hr3, aux_sequencePairOf] using smul_mem_A (hq 0) hsqrt
    · intro s
      fin_cases s
      · simpa [hr1, hr2, hr3, aux_sequencePairOf] using hlam
      · simpa [hr1, hr2, hr3, aux_sequencePairOf] using smul_mem_A (hq 1) hsqrt
  · intro s
    fin_cases s
    · simpa [caseOneExactSlotOf, hr0, hu, aux_sequencePairOf] using smul_mem_A hlam hsqrt
    · simpa [caseOneExactSlotOf, hr0, hu, aux_sequencePairOf] using
        caseOneExactM1Scale_spaced q hq
end Auto
