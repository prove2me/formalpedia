-- Prove2me | solution 1 for CirculantCompanionCore.lucas_mod4_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:38:51.409644+00:00
-- url     : https://prove2.me/submissions/36e4f06a-4e8d-4776-a2b9-83037f3af6b6

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n : Nat) :
    lucas (n + 6) % 4 = lucas n % 4 := by
  have hexp : lucas (n + 6) = 4 * (2 * lucas (n + 1) + lucas n) + lucas n := by
    simp only [lucas]
    omega
  rw [hexp]
  omega
