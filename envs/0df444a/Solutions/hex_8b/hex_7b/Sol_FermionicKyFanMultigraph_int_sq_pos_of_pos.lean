-- Prove2me | solution 1 for FermionicKyFanMultigraph.int_sq_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:37:22.474582+00:00
-- url     : https://prove2.me/submissions/b5f7fc2b-0ae6-4d13-8234-14e826d87efc

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution {x : Int} (hx : 0 < x) : 0 < x * x :=
  Int.mul_pos hx hx
