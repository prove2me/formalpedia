-- Prove2me | solution 1 for QEC.Coding.ProbabilisticConstruction.Resampling.prefixCount_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T19:29:32.125511+00:00
-- url     : https://prove2.me/submissions/8e420ae3-2db9-4cdb-89b9-d159e4d6821d

import Definitions.hex_10.hex_8b.Def_QEC_Coding_ProbabilisticConstruction_Resampling_TreeProbability
import Mathlib.Data.Fintype.Fin
import Definitions.hex_6f.hex_14.Def_QEC_Coding_ProbabilisticConstruction_Resampling_OccurrenceCounting
import Theorems.hex_e2.hex_83.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_advance_of_mem
import Theorems.hex_5f.hex_c1.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_advance_of_notMem
import Theorems.hex_04.hex_a1.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_mem_closedNeighbors
import Theorems.hex_16.hex_a4.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_nil_mem_witnessPaths
import Theorems.hex_7b.hex_a3.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_occurrenceHistory_length
import Theorems.hex_5c.hex_48.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_witnessPartition_zero
import Theorems.hex_84.hex_f6.Thm_QEC_Coding_ProbabilisticConstruction_avoid_empty
import Theorems.hex_9b.hex_17.Thm_QEC_Coding_ProbabilisticConstruction_avoid_insert
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.advance_of_mem
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.advance_of_notMem
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.mem_closedNeighbors
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.nil_mem_witnessPaths
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.occurrenceHistory_length
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.witnessPartition_zero
attribute [local simp] QEC.Coding.ProbabilisticConstruction.avoid_empty
attribute [local simp] QEC.Coding.ProbabilisticConstruction.avoid_insert



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling
open scoped BigOperators
variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]
variable (vars : I → Finset V) (bad : ∀ i, Set (∀ v : vars i, X v))
variable [∀ i, DecidablePred (· ∈ bad i)]
namespace QEC.Coding.ProbabilisticConstruction.Resampling
theorem _root_.solution (R : Table (X := X)) (i : I) (a b : ℕ)
    (hab : a < b) (ha : selected vars bad R a = some i) :
    prefixCount vars bad R a i < prefixCount vars bad R b i := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono hab.le), ?_⟩
  intro he
  have hm : a ∈ occurrences vars bad R b i := by simp [occurrences, hab, ha]
  rw [← he] at hm
  simpa [occurrences] using hm
end QEC.Coding.ProbabilisticConstruction.Resampling
