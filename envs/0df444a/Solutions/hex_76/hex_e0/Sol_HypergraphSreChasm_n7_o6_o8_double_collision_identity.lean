-- Prove2me | solution 1 for HypergraphSreChasm.n7_o6_o8_double_collision_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:49:14.688142+00:00
-- url     : https://prove2.me/submissions/766db3d9-96a8-4b54-a88d-9e8d8344a45c

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (x : Int) :
    (13 * x + 82 * x * x + 32 * x * x * x) - (1 + 126 * x * x)
      = (x - 1) * (4 * x - 1) * (8 * x - 1) := by
  grind
