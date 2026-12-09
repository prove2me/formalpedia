-- Prove2me | solution 1 for CirculantCompanionCore.lucas_six_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:39:08.1522+00:00
-- url     : https://prove2.me/submissions/f11aa1d0-58bf-435b-8562-b70596a28d88

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n : Nat) :
    lucas (n + 6) = 8 * lucas (n + 1) + 5 * lucas n := by
  simp only [lucas]
  omega
