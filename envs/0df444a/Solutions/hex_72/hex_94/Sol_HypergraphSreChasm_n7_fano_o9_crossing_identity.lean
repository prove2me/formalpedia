-- Prove2me | solution 1 for HypergraphSreChasm.n7_fano_o9_crossing_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:49:31.352187+00:00
-- url     : https://prove2.me/submissions/1fc4bfa7-9cda-4a72-9c4d-eed204fff19f

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (x : Int) :
    (7 * x + 56 * x * x + 64 * x * x * x) - (3 * x + 76 * x * x + 48 * x * x * x)
      = 4 * x * (1 - x) * (1 - 4 * x) := by
  grind
