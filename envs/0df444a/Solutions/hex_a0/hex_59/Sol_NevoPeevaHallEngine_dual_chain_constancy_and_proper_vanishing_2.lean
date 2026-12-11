-- Prove2me | solution 2 for NevoPeevaHallEngine.dual_chain_constancy_and_proper_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:02:00.680217+00:00
-- url     : https://prove2.me/submissions/c0fa40ad-57ec-4c43-ac1e-7adb3732e7bb

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {T : Nat} (hT : 0 < T)
    (c : Fin T → Int)
    (hstep : ∀ i : Nat, (hi : i + 1 < T) → c ⟨i + 1, hi⟩ = c ⟨i, Nat.lt_of_succ_lt hi⟩) :
    (∀ t : Fin T, c t = c ⟨0, hT⟩) ∧
    ((∃ t0 : Fin T, c t0 = 0) → ∀ t : Fin T, c t = 0) := by
  have hconst : ∀ (k : Nat) (hk : k < T), c ⟨k, hk⟩ = c ⟨0, hT⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        rw [hstep j hj, ih (Nat.lt_of_succ_lt hj)]
  have hall : ∀ t : Fin T, c t = c ⟨0, hT⟩ := fun ⟨k, hk⟩ => hconst k hk
  refine ⟨hall, ?_⟩
  rintro ⟨t0, ht0⟩ t
  rw [hall t, ← hall t0, ht0]
