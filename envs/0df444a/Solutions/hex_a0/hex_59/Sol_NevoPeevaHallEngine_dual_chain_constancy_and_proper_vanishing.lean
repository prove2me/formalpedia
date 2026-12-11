-- Prove2me | solution 1 for NevoPeevaHallEngine.dual_chain_constancy_and_proper_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:00:31.357145+00:00
-- url     : https://prove2.me/submissions/218f4f1c-a6dc-46a5-acad-d66f5c056a29

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {T : Nat} (hT : 0 < T)
    (c : Fin T → Int)
    (hstep : ∀ i : Nat, (hi : i + 1 < T) → c ⟨i + 1, hi⟩ = c ⟨i, Nat.lt_of_succ_lt hi⟩) :
    (∀ t : Fin T, c t = c ⟨0, hT⟩) ∧
    ((∃ t0 : Fin T, c t0 = 0) → ∀ t : Fin T, c t = 0) := by
  have key : ∀ i : Nat, (hi : i < T) → c ⟨i, hi⟩ = c ⟨0, hT⟩ := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ k ih => intro hi; rw [hstep k hi]; exact ih _
  have h1 : ∀ t : Fin T, c t = c ⟨0, hT⟩ := fun t => key t.1 t.2
  refine ⟨h1, ?_⟩
  rintro ⟨t0, h0⟩ t
  rw [h1 t, ← h1 t0, h0]
