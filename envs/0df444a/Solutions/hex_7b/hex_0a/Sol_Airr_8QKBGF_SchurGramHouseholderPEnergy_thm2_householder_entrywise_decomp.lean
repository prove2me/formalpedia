-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:57:03.081255+00:00
-- url     : https://prove2.me/submissions/62d9de44-2c3e-4903-80a3-374757e2dc7c

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (p : Int) :
    (1 - 2 * p) * (1 - 2 * p) = (1 - 4 * p) + 4 * p * p := by
  grind
