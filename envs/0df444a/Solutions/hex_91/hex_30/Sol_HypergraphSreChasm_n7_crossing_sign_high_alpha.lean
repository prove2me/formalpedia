-- Prove2me | solution 1 for HypergraphSreChasm.n7_crossing_sign_high_alpha
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:49:42.762794+00:00
-- url     : https://prove2.me/submissions/f244ea49-3c17-4286-82b5-d83968904433

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (a b : Int) (ha : 0 < a) (hab : 32 * a < b) :
    0 < a * (b - a) * (b - 32 * a) := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < b - 32 * a := by omega
  have h3 : 0 < a * (b - a) := Int.mul_pos ha h1
  exact Int.mul_pos h3 h2
