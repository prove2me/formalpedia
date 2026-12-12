-- Prove2me | solution 1 for PermutationRootsConjTExt.gcd_succ_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:12:08.063301+00:00
-- url     : https://prove2.me/submissions/4a8fa583-3aa4-425b-955a-8aaa5c378be3

import Mathlib
import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (n : Nat) : Nat.gcd (n + 1) n = 1 := by simp
