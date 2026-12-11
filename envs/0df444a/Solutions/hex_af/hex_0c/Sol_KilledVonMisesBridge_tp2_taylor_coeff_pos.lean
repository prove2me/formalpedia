-- Prove2me | solution 1 for KilledVonMisesBridge.tp2_taylor_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:09:46.367582+00:00
-- url     : https://prove2.me/submissions/8c872350-61e7-42b3-9295-1ebd59ae7074

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (n : Nat) (hn : 3 ≤ n) :
    (0 : Int) < 2 * (n : Int) - 4 := by
  omega
