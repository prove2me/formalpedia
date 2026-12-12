-- Prove2me | solution 1 for AbelianRamsey.ext_22110_ap3
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:23:36.454415+00:00
-- url     : https://prove2.me/submissions/2e55e422-cf28-4186-bc71-311aad3a9c1d

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (x : Nat) :
    (∃ s, parikh2 2 2 s ≠ parikh2 1 1 s) ∧
    (∃ s, parikh2 1 1 s ≠ parikh2 0 x s) ∧
    (∃ s, parikh2 2 2 s ≠ parikh2 0 x s) := by
  refine ⟨⟨2, by decide⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · by_cases h : x = 0 <;> simp [parikh2, h]
  · by_cases h : x = 0 <;> simp [parikh2, h]
