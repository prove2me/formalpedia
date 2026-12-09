-- Prove2me | solution 1 for LinearSwapRegretCore.sumFin_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:53:44.34493+00:00
-- url     : https://prove2.me/submissions/17d40e26-74d3-44cb-b19a-09dd2e9a93d2

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem solution {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => unfold sumFin; exact (Int.mul_zero c).symm
  | succ n ih => unfold sumFin; rw [ih (fun i => f i.castSucc), Int.mul_add]
