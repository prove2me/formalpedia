-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_cubic_amgm_identity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:55:16.965245+00:00
-- url     : https://prove2.me/submissions/6ec73dcd-31f7-4ee0-bf6f-2b0195296a9f

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (X Y : Int) :
    4 * (X + Y) ^ 3 - 27 * X * Y ^ 2 = (2 * X - Y) ^ 2 * (X + 4 * Y) := by
  grind
