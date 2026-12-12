-- Prove2me | solution 1 for Airr_86VV0F.OV97.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:32:15.553452+00:00
-- url     : https://prove2.me/submissions/c6efba02-fcc1-4ad9-a14d-57a2d97af915

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution {n : Int} (hn : 0 < n) (k : Nat) : 0 < n ^ k := by
  exact Int.pow_pos hn
