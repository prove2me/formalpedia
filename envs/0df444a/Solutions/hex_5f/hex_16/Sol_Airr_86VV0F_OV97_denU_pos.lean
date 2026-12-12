-- Prove2me | solution 1 for Airr_86VV0F.OV97.denU_pos
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:37:06.733141+00:00
-- url     : https://prove2.me/submissions/f96591f4-1061-4e8d-953a-fe376c7c8127

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) (hn : 4 ≤ n) (hm : 0 ≤ m) : 0 < denU n m := by
  unfold denU
  exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by omega) (by omega)) (by omega)
