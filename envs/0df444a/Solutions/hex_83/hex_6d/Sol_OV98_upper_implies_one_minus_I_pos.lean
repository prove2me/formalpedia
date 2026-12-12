-- Prove2me | solution 1 for OV98.upper_implies_one_minus_I_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:59:33.260097+00:00
-- url     : https://prove2.me/submissions/d1329b70-4efe-4b46-9e8c-b94e09188444

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (n : Nat) (hn : 3 ≤ n) :
    (4 * (n : Int) - 1) < 8 * ((n : Int) - 1) := by
  omega
