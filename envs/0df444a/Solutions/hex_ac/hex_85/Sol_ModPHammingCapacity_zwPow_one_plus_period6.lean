-- Prove2me | solution 1 for ModPHammingCapacity.zwPow_one_plus_period6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:18:08.146377+00:00
-- url     : https://prove2.me/submissions/bb150c75-49aa-4aae-a1a5-d46cb0e1aeba

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (k : Nat) :
    zwPow (1, 1) (k + 6) = zwPow (1, 1) k := by
  rw [show k + 6 = k + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [zwPow]
  generalize zwPow (1, 1) k = z
  obtain ⟨a, b⟩ := z
  simp only [zwMul]
  refine Prod.ext ?_ ?_ <;> simp <;> ring
