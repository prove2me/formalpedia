-- Prove2me | solution 1 for QuditBH.walk_degree_exact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:27.555628+00:00
-- url     : https://prove2.me/submissions/4e1cb687-d69f-404b-8baa-d7cb1f94ca62

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (d : Nat) (hd : 2 <= d) :
    1 <= walkM d ∧ 1 <= walkK d ∧ walkM d + walkK d = d := by
  unfold walkK walkM
  split <;> omega
