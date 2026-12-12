-- Prove2me | solution 1 for Airr_8BJV10.qsqrt13_norm_q5_kills_all_except_2_3_5_13_23
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:35:29.814758+00:00
-- url     : https://prove2.me/submissions/96a224ca-1eae-4a47-b657-e67933bdfb05

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    (∀ i : Fin 9,
      let t : Int := (i.val : Int) - 4
      let v := (t ^ 2 - 13).natAbs
      v = 3 ∨ v = 4 ∨ v = 9 ∨ v = 12 ∨ v = 13) ∧
    ((6 : Int) ^ 2 - 13 = 23) := by
  decide
