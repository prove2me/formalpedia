-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailCoverMeasDisjointExcursionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T00:16:47.277544+00:00
-- url     : https://prove2.me/submissions/82db45b4-46db-4220-ad79-0d24706311fb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_8f.hex_a2.Thm_Kyprianou_Ch06_Bridges_priorTailStrictDisjointV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_55.hex_1c.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddExcursionV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution (s : NNReal) :
    MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∧
    MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} ∧
    Disjoint {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}
      {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} ∧
    ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = Set.univ) := by
  have hGen : ∀ (nu : Measure (NNReal × WithTop NNReal)) (t : NNReal),
      (nu.restrict {a : NNReal × WithTop NNReal | a.1 ≤ t}).restrict
        {a : NNReal × WithTop NNReal | t < a.1} = 0 :=
    fun nu t => Kyprianou.Ch06.Bridges.priorTailStrictDisjointV2 nu t
  have hDisjUse : ∀ mu : Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2),
      (mu.restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}).restrict
        {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = 0 :=
    fun mu => Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2 mu s
  have hAddUse : ∀ mu : Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2),
      mu.restrict ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}) =
        mu.restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} +
          mu.restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} :=
    fun mu => Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2 mu s
  have hFst : Measurable (Prod.fst : NNReal × Kyprianou.Ch06.ExcursionMarkV2 → NNReal) :=
    measurable_fst
  have hLe : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} := by
    have heq : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} =
        Prod.fst ⁻¹' (Set.Iic s) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    rw [heq]
    exact hFst measurableSet_Iic
  have hLt : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by
    have heq : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} =
        Prod.fst ⁻¹' (Set.Ioi s) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    rw [heq]
    exact hFst measurableSet_Ioi
  have hDis : Disjoint {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}
      {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by
    rw [Set.disjoint_left]
    intro a ha hb
    simp only [Set.mem_ofPred_eq] at ha hb
    exact absurd hb (not_lt_of_ge ha)
  have hCov : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro a
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : a.1 ≤ s
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge h)
  exact ⟨hLe, hLt, hDis, hCov⟩
