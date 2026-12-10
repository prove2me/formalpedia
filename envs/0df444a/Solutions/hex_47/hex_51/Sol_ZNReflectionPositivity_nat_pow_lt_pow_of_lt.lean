-- Prove2me | solution 1 for ZNReflectionPositivity.nat_pow_lt_pow_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:20:28.381832+00:00
-- url     : https://prove2.me/submissions/cffce50b-a9e6-4547-aa5a-d486c9864f82

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution {N a b : Nat} (hN : 2 ≤ N) (hab : a < b) : N ^ a < N ^ b := by
  have h1 : 1 < N := by omega
  induction hab with
  | refl =>
    calc N ^ a = N ^ a * 1 := by omega
      _ < N ^ a * N := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by omega))
      _ = N ^ (a + 1) := by rw [Nat.pow_succ]
  | @step m _ ih =>
    calc N ^ a < N ^ m := ih
      _ = N ^ m * 1 := by omega
      _ < N ^ m * N := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by omega))
      _ = N ^ (m + 1) := by rw [Nat.pow_succ]
