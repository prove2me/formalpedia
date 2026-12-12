-- Prove2me | solution 2 for Airr_86VV0F.OV97.denU_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:46:03.489801+00:00
-- url     : https://prove2.me/submissions/dc419239-b038-4a11-b7ea-3ee42debf8a9

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) (hn : 4 ≤ n) (hm : 0 ≤ m) : 0 < denU n m := by
  unfold denU
  have h1 : 0 < (n + m) * (3 * n + 3 * m - 2) := Int.mul_pos (by omega) (by omega)
  omega
