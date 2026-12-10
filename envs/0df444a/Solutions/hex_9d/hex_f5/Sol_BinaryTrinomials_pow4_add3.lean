-- Prove2me | solution 1 for BinaryTrinomials.pow4_add3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:44:56.518324+00:00
-- url     : https://prove2.me/submissions/e0bcba48-894f-4582-aff4-bf7dbc696c34

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 3) = 64 * pow4 k := by
  simp only [pow4]; omega
