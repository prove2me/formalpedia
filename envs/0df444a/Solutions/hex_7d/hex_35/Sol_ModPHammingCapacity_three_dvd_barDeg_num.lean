-- Prove2me | solution 1 for ModPHammingCapacity.three_dvd_barDeg_num
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:28:05.267607+00:00
-- url     : https://prove2.me/submissions/d1597a02-9654-42e5-9641-a15bc2c3f024

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (n : Nat) :
    3 ∣ (2 * ((2 ^ n : Nat) : Int) - zwTrace (zwPow (1, 1) n)) := by
  induction n with
  | zero => simp [zwPow, zwTrace]
  | succ n ih =>
    have h : zwPow (1, 1) (n + 1) = zwMul (zwPow (1, 1) n) (1, 1) := rfl
    rw [h]
    generalize zwPow (1, 1) n = z at ih ⊢
    obtain ⟨a, b⟩ := z
    simp only [zwTrace, zwMul] at ih ⊢
    push_cast at ih ⊢
    rw [pow_succ]
    omega
