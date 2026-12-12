-- Prove2me | solution 1 for AbelianRamsey.split_leading_false
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:21:40.520255+00:00
-- url     : https://prove2.me/submissions/91f3c8b8-b2c7-4576-8553-5cf6a985395b

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution : ∀ (u : List Bool),
    true ∈ u → ∃ t rest, u = List.replicate t false ++ [true] ++ rest := by
  intro u
  induction u with
  | nil => simp
  | cons x xs ih =>
    intro h
    cases x with
    | true => exact ⟨0, xs, rfl⟩
    | false =>
      obtain ⟨t, rest, rfl⟩ := ih (by simpa using h)
      exact ⟨t + 1, rest, by simp [List.replicate_succ]⟩
