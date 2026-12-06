-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_extinction_empty_rep
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T00:19:58.992215+00:00
-- url     : https://prove2.me/submissions/ef29a5af-f8a6-4f6e-8ab1-06e0df75a93b

import Definitions.hex_2b.hex_ea.Def_Kyprianou_Ch10_DraftSourceBundle_rep
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ Y.process t.toNNReal ω = 0)),
      Kyprianou.Ch10.StageD.extinction Y ω = (⊤ : Kyprianou.Ch10.Mass) := by
  intro Ω inst Y ω h
  classical
  simp [Kyprianou.Ch10.StageD.extinction, h]
