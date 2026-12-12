-- Prove2me | solution 1 for AbelianRamsey.split_leading_true
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:20:43.391169+00:00
-- url     : https://prove2.me/submissions/61d59ccb-858e-4e02-b0c7-6ff63fe375ba

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution : ∀ (u : List Bool),
    false ∈ u → ∃ t rest, u = List.replicate t true ++ [false] ++ rest := by
  intro u
  induction u with
  | nil => simp
  | cons x xs ih =>
    intro h
    cases x with
    | false => exact ⟨0, xs, rfl⟩
    | true =>
      obtain ⟨t, rest, rfl⟩ := ih (by simpa using h)
      exact ⟨t + 1, rest, by simp [List.replicate_succ]⟩
