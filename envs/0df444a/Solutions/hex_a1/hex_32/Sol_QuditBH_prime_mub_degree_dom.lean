-- Prove2me | solution 1 for QuditBH.prime_mub_degree_dom
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:29.658572+00:00
-- url     : https://prove2.me/submissions/488fa7e2-eaaf-4588-9053-d3dd6d7f6002

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K k m : Nat) (hk : k < K) :
    k <= (k * 1) % K + (k * m) % K := by
  rw [Nat.mul_one, Nat.mod_eq_of_lt hk]
  omega
