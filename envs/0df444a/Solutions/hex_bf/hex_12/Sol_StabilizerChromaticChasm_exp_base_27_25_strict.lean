-- Prove2me | solution 1 for StabilizerChromaticChasm.exp_base_27_25_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:51:51.308697+00:00
-- url     : https://prove2.me/submissions/8f45ea22-9e4e-4d80-90ef-4273e4d44b79

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution (m : Nat) (hm : 1 ≤ m) :
    25 ^ m < 27 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      have hlt : 25 ^ (j + 1) < 27 ^ (j + 1) := ih (by omega)
      have h1 : 25 ^ (j + 2) = 25 ^ (j + 1) * 25 := Nat.pow_succ 25 (j + 1)
      have h2 : 27 ^ (j + 2) = 27 ^ (j + 1) * 27 := Nat.pow_succ 27 (j + 1)
      rw [h1, h2]
      have ha : 25 ^ (j + 1) * 25 < 27 ^ (j + 1) * 25 := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      have hb : 27 ^ (j + 1) * 25 < 27 ^ (j + 1) * 27 :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      exact Nat.lt_trans ha hb
