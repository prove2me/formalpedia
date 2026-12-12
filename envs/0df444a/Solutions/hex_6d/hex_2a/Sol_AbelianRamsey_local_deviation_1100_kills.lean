-- Prove2me | solution 1 for AbelianRamsey.local_deviation_1100_kills
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:25:42.541226+00:00
-- url     : https://prove2.me/submissions/f99c4a86-4683-4c62-a789-2a5b7e6c5691

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution :
    hasAp3List [0, 0, 1, 1, 0, 1] = true ∧
    hasAp3List [1, 1, 0, 0, 1, 0] = true ∧
    (∀ b : Bool, hasAp3List [1, 1, 0, 0, 1, 1, 0, 0, 0, if b then 1 else 0] = true) ∧
    (∀ b : Bool, hasAp3List [0, 0, 1, 1, 0, 0, 1, 1, 1, if b then 1 else 0] = true) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro b
    cases b <;> decide +kernel
  · intro b
    cases b <;> decide +kernel
