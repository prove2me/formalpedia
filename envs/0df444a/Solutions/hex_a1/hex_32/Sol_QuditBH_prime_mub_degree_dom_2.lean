-- Prove2me | solution 2 for QuditBH.prime_mub_degree_dom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:04:38.216188+00:00
-- url     : https://prove2.me/submissions/316fc15f-c712-4b97-be50-49a7591bb950

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K k m : Nat) (hk : k < K) :
    k <= (k * 1) % K + (k * m) % K := by
  have h1 : (k * 1) % K = k := by
    rw [Nat.mul_one]
    exact Nat.mod_eq_of_lt hk
  omega
