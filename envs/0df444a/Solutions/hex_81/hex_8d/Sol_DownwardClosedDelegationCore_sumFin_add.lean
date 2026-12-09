-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:00:47.680956+00:00
-- url     : https://prove2.me/submissions/b147b5b5-2a0d-43a3-ab47-d7fd376692c3

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => unfold sumFin; omega
  | succ n ih => unfold sumFin; dsimp only; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega
