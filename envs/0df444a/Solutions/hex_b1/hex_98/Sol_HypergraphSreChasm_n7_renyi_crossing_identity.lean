-- Prove2me | solution 1 for HypergraphSreChasm.n7_renyi_crossing_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:48:57.995665+00:00
-- url     : https://prove2.me/submissions/5fb4f695-4546-4056-b3f1-f4aa3582600f

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (x : Int) :
    (x + 30 * x * x + 96 * x * x * x) - (63 * x * x + 64 * x * x * x)
      = x * (1 - x) * (1 - 32 * x) := by
  grind
