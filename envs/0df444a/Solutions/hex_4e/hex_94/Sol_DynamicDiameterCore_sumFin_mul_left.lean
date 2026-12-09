-- Prove2me | solution 1 for DynamicDiameterCore.sumFin_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:38:29.641813+00:00
-- url     : https://prove2.me/submissions/2083278b-64a1-4ba7-8b78-ef5409592264

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem solution {d : Nat} (c : Int) (f : Fin d → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction d with
  | zero => unfold sumFin; exact (Int.mul_zero c).symm
  | succ d ih => unfold sumFin; rw [ih (fun i => f i.castSucc), Int.mul_add]
