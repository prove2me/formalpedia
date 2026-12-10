-- Prove2me | solution 1 for HypergraphSreChasm.dickson_even_strictly_tighter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:50:33.600043+00:00
-- url     : https://prove2.me/submissions/908e3fe8-84ea-4f0b-892b-cd4a66eadac6

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (n : Nat) (hn : 2 ≤ n) :
    3 * 2 ^ (n - 1) - 1 < 5 * 2 ^ (n - 1) - 2 := by
  have hpow : 2 ≤ 2 ^ (n - 1) := by
    have h1 : 1 ≤ n - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) h1
  omega
