-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailUnionCoverMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T01:57:42.56217+00:00
-- url     : https://prove2.me/submissions/2c72e3ed-886c-498f-a39a-ab6684edbe85

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_73.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailSymmRestrictVanishMeasV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
    MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hFst : Measurable (Prod.fst : NNReal × ExcursionMarkV2 → NNReal) := measurable_fst
  have hA : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hFst measurableSet_Iic
  have hB : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hFst measurableSet_Ioi
  have hDisj : Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    rw [Set.disjoint_left]
    intro a ha hb
    simp only [Set.mem_ofPred_eq] at ha hb
    exact lt_irrefl s (lt_of_lt_of_le hb ha)
  have hCover : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro a
    by_cases h : a.1 ≤ s
    · simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl h
    · simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr (lt_of_not_ge h)
  have hUnionComm : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := Set.union_comm _ _
  have hInterEmpty : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle hlt
    exact lt_irrefl s (lt_of_lt_of_le hlt hle)
  have hProjUse := hProj
  have hAUse := hA
  have hBUse := hB
  have hDisjUse := hDisj
  have hCoverUse := hCover
  have hUnionCommUse := hUnionComm
  have hInterEmptyUse := hInterEmpty
  exact ⟨hA, hB, hDisj, hCover⟩
