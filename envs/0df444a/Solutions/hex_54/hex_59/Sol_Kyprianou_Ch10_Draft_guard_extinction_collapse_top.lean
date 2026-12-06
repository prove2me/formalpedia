-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_extinction_collapse_top
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T02:42:28.79071+00:00
-- url     : https://prove2.me/submissions/605ac83f-17ce-4fa7-9cd5-fdb688bd7029

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ Y.process t.toNNReal ω = 0)),
      Kyprianou.Ch10.StageD.extinction Y ω = (⊤ : Kyprianou.Ch10.Mass) := by
  intro Ω inst Y ω h
  classical
  have hset : {t : Kyprianou.Ch10.Mass | t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧ 0 < t ∧
      Y.process t.toNNReal ω = 0} = (∅ : Set Kyprianou.Ch10.Mass) := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · intro ht
      exact (h ⟨t, ht⟩).elim
    · intro ht
      exact absurd ht (by simp)
  rw [Kyprianou.Ch10.StageD.extinction, hset]
  exact WithTop.sInf_empty
