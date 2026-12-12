-- Prove2me | solution 2 for QuditBH.walk_degree_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:04:49.666088+00:00
-- url     : https://prove2.me/submissions/dd961b03-76e6-4d7b-946f-46335c735c1e

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (d : Nat) (hd : 2 <= d) :
    1 <= walkM d ∧ 1 <= walkK d ∧ walkM d + walkK d = d := by
  unfold walkK walkM
  split <;> omega
