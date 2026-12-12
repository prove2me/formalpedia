-- Prove2me | solution 2 for PermutationRootsConjTExt.gcd_succ_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:13:49.357286+00:00
-- url     : https://prove2.me/submissions/b8de1a55-2b59-4a86-9aec-4a57d6fac990

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (n : Nat) : Nat.gcd (n + 1) n = 1 := by
  have h : Nat.gcd n (n + 1) = Nat.gcd n 1 := by
    have h1 := Nat.gcd_add_self_right n 1
    have hcomm : n + 1 = 1 + n := Nat.add_comm n 1
    rw [hcomm, h1]
  rw [Nat.gcd_comm, h, Nat.gcd_one_right]
