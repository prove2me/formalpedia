-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.pow_strict_mono_base
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:13:06.190307+00:00
-- url     : https://prove2.me/submissions/ee586b87-4ae7-4ae5-b9cf-8e6c4190affb

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (a b n : Nat) (hab : a < b) (hn : 1 ≤ n) :
    a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 =>
      rw [Nat.zero_add, Nat.pow_one, Nat.pow_one]
      exact hab
    | j + 1 =>
      have hprev : a ^ (j + 1) < b ^ (j + 1) := ih (Nat.succ_le_succ (Nat.zero_le j))
      rw [Nat.pow_succ, Nat.pow_succ]
      have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) hab
      have h1 : a ^ (j + 1) * a ≤ a ^ (j + 1) * b :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (j + 1) * b < b ^ (j + 1) * b :=
        Nat.mul_lt_mul_of_pos_right hprev hb_pos
      exact Nat.lt_of_le_of_lt h1 h2
