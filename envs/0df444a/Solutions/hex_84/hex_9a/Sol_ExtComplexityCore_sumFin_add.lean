-- Prove2me | solution 1 for ExtComplexityCore.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:39:10.841978+00:00
-- url     : https://prove2.me/submissions/b1a61d43-facf-4eb3-8fb1-a416442f4eb6

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem solution {r : Nat} (f g : Fin r → Int) :
    sumFin (fun k => f k + g k) = sumFin f + sumFin g := by
  induction r with
  | zero => unfold sumFin; omega
  | succ r ih =>
    unfold sumFin
    dsimp only
    rw [ih (fun k => f k.castSucc) (fun k => g k.castSucc)]
    omega
