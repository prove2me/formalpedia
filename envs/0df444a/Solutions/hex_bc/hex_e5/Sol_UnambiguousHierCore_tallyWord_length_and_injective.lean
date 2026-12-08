-- Prove2me | solution 1 for UnambiguousHierCore.tallyWord_length_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:05:50.097584+00:00
-- url     : https://prove2.me/submissions/8fe7c3ca-3cd8-436f-b51b-88b1f11575a6

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem solution :
    (∀ n : Nat, (tallyWord n).length = n) ∧
    (∀ n m : Nat, tallyWord n = tallyWord m → n = m) := by
  have hlen : ∀ n : Nat, (tallyWord n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold tallyWord
      simp [ih]
  refine ⟨hlen, ?_⟩
  intro n m heq
  have h := congrArg List.length heq
  rw [hlen n, hlen m] at h
  exact h
