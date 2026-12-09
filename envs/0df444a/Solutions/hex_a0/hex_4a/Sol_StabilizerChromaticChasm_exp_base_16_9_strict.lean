-- Prove2me | solution 1 for StabilizerChromaticChasm.exp_base_16_9_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:50:17.155433+00:00
-- url     : https://prove2.me/submissions/35b76d2b-9265-4ef3-b5c4-0aa5079b5e83

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution (m : Nat) (hm : 1 ≤ m) :
    9 ^ m < 16 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      have hlt : 9 ^ (j + 1) < 16 ^ (j + 1) := ih (by omega)
      have h1 : 9 ^ (j + 2) = 9 ^ (j + 1) * 9 := Nat.pow_succ 9 (j + 1)
      have h2 : 16 ^ (j + 2) = 16 ^ (j + 1) * 16 := Nat.pow_succ 16 (j + 1)
      rw [h1, h2]
      have ha : 9 ^ (j + 1) * 9 < 16 ^ (j + 1) * 9 := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      have hb : 16 ^ (j + 1) * 9 < 16 ^ (j + 1) * 16 :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      exact Nat.lt_trans ha hb
