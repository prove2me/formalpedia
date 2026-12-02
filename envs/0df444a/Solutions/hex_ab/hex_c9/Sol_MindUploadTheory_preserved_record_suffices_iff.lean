-- Prove2me | solution 1 for MindUploadTheory.preserved_record_suffices_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:23.760156+00:00
-- url     : https://prove2.me/submissions/a21b60d3-6140-4dc4-bb44-8e63619938e8

import Mathlib.Logic.Basic

theorem solution {S P I O : Type*} [Nonempty O]
    (step : S → I → S) (out : S → O) (preserve : S → P) :
    (∃ restore : P → List I → O,
      ∀ (s : S) (w : List I), restore (preserve s) w = out (w.foldl step s)) ↔
    (∀ s t : S, preserve s = preserve t →
      ∀ w : List I, out (w.foldl step s) = out (w.foldl step t)) := by
  classical
  constructor
  · -- Both outputs equal the value that `restore` reads off the same record.
    rintro ⟨restore, hr⟩ s t hst w
    rw [← hr s w, ← hr t w, hst]
  · -- Read the outputs from any state that left the record; otherwise return a default.
    intro h
    refine ⟨fun p w =>
      if hp : ∃ s, preserve s = p then out (w.foldl step hp.choose)
      else Classical.choice (inferInstance : Nonempty O), ?_⟩
    intro s w
    have hp : ∃ s', preserve s' = preserve s := ⟨s, rfl⟩
    simp only [dif_pos hp]
    exact h _ _ hp.choose_spec w
