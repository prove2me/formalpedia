-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:56:15.102808+00:00
-- url     : https://prove2.me/submissions/72f11d48-4fe4-4ccd-a7a3-2dad96084210

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (tau z S : Int) :
    S * (tau * tau + S * tau + z) + (S - tau) * (S * tau + 2 * z)
      - 2 * (S - tau) * (tau * tau + S * tau + z) = 2 * tau * tau * tau + S * z := by
  grind
