-- Prove2me | solution 2 for ModPHammingCapacity.zwPow_one_plus_period6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:54:56.62221+00:00
-- url     : https://prove2.me/submissions/27b129ae-48f1-4389-a6fa-6dfd30d3ca3b

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (k : Nat) :
    zwPow (1, 1) (k + 6) = zwPow (1, 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : k + 1 + 6 = (k + 6) + 1 := by omega
      rw [h, zwPow, ih, ← zwPow]
