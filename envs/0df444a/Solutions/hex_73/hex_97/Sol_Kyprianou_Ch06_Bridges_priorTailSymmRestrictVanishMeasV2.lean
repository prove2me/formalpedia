-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailSymmRestrictVanishMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T01:46:02.554485+00:00
-- url     : https://prove2.me/submissions/dbb5f06e-efb8-4359-a0fc-998b94764594

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
    MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0 := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hFst : Measurable (Prod.fst : NNReal × ExcursionMarkV2 → NNReal) := measurable_fst
  have hA : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hFst measurableSet_Iic
  have hB : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hFst measurableSet_Ioi
  have hInter : {a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hlt hle
    exact lt_irrefl s (lt_of_lt_of_le hlt hle)
  have hComm : ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := Set.inter_comm _ _
  have hSwap : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = ∅ := by
    rw [← hComm]
    exact hInter
  have hRestrict : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := Measure.restrict_restrict hA
  have hEmpty : mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = 0 := by
    rw [hSwap]
    exact Measure.restrict_empty
  have hVanish : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0 := by
    rw [hRestrict]
    exact hEmpty
  have hProjUse := hProj
  have hFstUse := hFst
  have hCommUse := hComm
  have hSwapUse := hSwap
  exact ⟨hA, hB, hVanish⟩
