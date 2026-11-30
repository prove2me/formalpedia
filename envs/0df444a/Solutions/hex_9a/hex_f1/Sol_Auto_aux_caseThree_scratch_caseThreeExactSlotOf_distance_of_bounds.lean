-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeExactSlotOf_distance_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:43.696886+00:00
-- url     : https://prove2.me/submissions/bf94de35-3025-4ddb-afee-90a4bdec4830

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_c5.hex_19.Thm_Auto_aux_withinSequenceDistance_symm
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm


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
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (R : ℕ)
    (hlamq : ∀ s : Fin 2, SequenceDistance lam (q.1 s) ≤ (R : WithTop ℕ))
    (hqq : SequenceDistance (q.1 0) (q.1 1) ≤ (R : WithTop ℕ)) (r : Fin 3) :
    sequencePairDistance (scratch_caseThreeExactSlotOf lam q r).1 ≤ (R : WithTop ℕ) := by
  have hlamq₀ : WithinSequenceDistance lam (q.1 0) R :=
    aux_withinSequenceDistance_of_sequenceDistance_le hlam (hlamq 0)
  have hlamq₁ : WithinSequenceDistance lam (q.1 1) R :=
    aux_withinSequenceDistance_of_sequenceDistance_le hlam (hlamq 1)
  have hq₀lam : WithinSequenceDistance (q.1 0) lam R :=
    aux_withinSequenceDistance_symm.mp hlamq₀
  have hq₁lam : WithinSequenceDistance (q.1 1) lam R :=
    aux_withinSequenceDistance_symm.mp hlamq₁
  have hq₀q₁ : WithinSequenceDistance (q.1 0) (q.1 1) R :=
    aux_withinSequenceDistance_of_sequenceDistance_le (hq 0) hqq
  have hq₁q₀ : WithinSequenceDistance (q.1 1) (q.1 0) R :=
    aux_withinSequenceDistance_symm.mp hq₀q₁
  have hfirst : WithinSequenceDistance (q.1 0)
      (scratch_caseThreeLambdaMaxSecondScale lam q) R := by
    intro j
    constructor
    · exact (hq₀lam j).1.trans (le_max_left _ _)
    · change max (lam j) (q.1 1 j) ≤ q.1 0 (j + (R : ℤ))
      exact max_le (hq₀lam j).2 (hq₀q₁ j).2
  have hsecond : WithinSequenceDistance lam (scratch_caseThreeMaxScale q) R := by
    intro j
    constructor
    · exact (hlamq₀ j).1.trans (le_max_left _ _)
    · change max (q.1 0 j) (q.1 1 j) ≤ lam (j + (R : ℤ))
      exact max_le (hlamq₀ j).2 (hlamq₁ j).2
  have huone : WithinSequenceDistance (q.1 1)
      (scratch_caseThreeLambdaMaxFirstScale lam q) R := by
    intro j
    constructor
    · exact (hq₁lam j).1.trans (le_max_left _ _)
    · change max (lam j) (q.1 0 j) ≤ q.1 1 (j + (R : ℤ))
      exact max_le (hq₁lam j).2 (hq₁q₀ j).2
  unfold sequencePairDistance
  by_cases hqu : q.2 = 0
  · by_cases hr0 : r = 0
    · simp only [scratch_caseThreeExactSlotOf, dif_pos hqu, if_pos hr0,
        aux_sequencePairOf]
      exact aux_sequenceDistance_le_of_within hfirst
    · by_cases hr1 : r = 1
      · simp only [scratch_caseThreeExactSlotOf, dif_pos hqu, if_neg hr0, if_pos hr1,
          aux_sequencePairOf]
        exact aux_sequenceDistance_le_of_within hsecond
      · simp only [scratch_caseThreeExactSlotOf, dif_pos hqu, if_neg hr0, if_neg hr1,
          aux_sequencePairOf]
        exact aux_sequenceDistance_le_of_within hsecond
  · by_cases hr0 : r = 0
    · simp only [scratch_caseThreeExactSlotOf, dif_neg hqu, if_pos hr0,
        aux_sequencePairOf]
      rw [sequenceDistance_comm]
      exact aux_sequenceDistance_le_of_within huone
    · simpa [scratch_caseThreeExactSlotOf, hqu, hr0] using hqq
end Auto.aux_caseThree
