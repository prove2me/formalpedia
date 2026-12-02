-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailRestrictOrthogonalMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:23:28.059156+00:00
-- url     : https://prove2.me/submissions/02e92d51-a3fd-4f21-b8a5-39f5059d3768

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_6c.hex_4a.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverMeasV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal)
    (mu : Measure (NNReal × ExcursionMarkV2)) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 ∧
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0 := by
  have hAll := Kyprianou.Ch06.Bridges.priorTailUnionCoverMeasV2 s
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hAll.1
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hAll.2.1
  have hDisj : Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} := hAll.2.2.1
  have hCover : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := hAll.2.2.2
  have hInter1 : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle hlt
    exact lt_irrefl s (lt_of_lt_of_le hlt hle)
  have hInter2 : {a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hlt hle
    exact lt_irrefl s (lt_of_lt_of_le hlt hle)
  have hR1 : ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) = mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := Measure.restrict_restrict hMeasTail
  have hR2 : ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := Measure.restrict_restrict hMeasPrior
  have hZ1 : ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) = 0 := by
    rw [hR1, hInter2, Measure.restrict_empty]
  have hZ2 : ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = 0 := by
    rw [hR2, hInter1, Measure.restrict_empty]
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hMeasPriorUse := hMeasPrior
  have hMeasTailUse := hMeasTail
  have hDisjUse := hDisj
  have hCoverUse := hCover
  have hR1Use := hR1
  have hR2Use := hR2
  have hProjUse := hProj
  exact ⟨hZ1, hZ2⟩
