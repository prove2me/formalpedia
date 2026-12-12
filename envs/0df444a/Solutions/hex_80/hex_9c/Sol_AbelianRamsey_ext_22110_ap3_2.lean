-- Prove2me | solution 2 for AbelianRamsey.ext_22110_ap3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:26:27.228897+00:00
-- url     : https://prove2.me/submissions/56118ec3-f9b5-4207-ae87-a3e6aa7e9e97

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (x : Nat) :
    (∃ s, parikh2 2 2 s ≠ parikh2 1 1 s) ∧
    (∃ s, parikh2 1 1 s ≠ parikh2 0 x s) ∧
    (∃ s, parikh2 2 2 s ≠ parikh2 0 x s) := by
  refine ⟨⟨2, by decide⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · unfold parikh2; simp; split <;> omega
  · unfold parikh2; simp; split <;> omega
