-- Prove2me | solution 1 for PermutationRootsConjTExt.gcd_one_add_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:12:46.810855+00:00
-- url     : https://prove2.me/submissions/47ac13db-1c7b-4ed7-b40a-24acc1d08c7e

import Mathlib
import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (i q : Nat) : Nat.gcd (1 + i * q) q = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_comm] ; simp [Nat.gcd_comm]
