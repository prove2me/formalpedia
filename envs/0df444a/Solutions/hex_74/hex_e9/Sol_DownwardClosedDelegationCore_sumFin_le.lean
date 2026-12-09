-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumFin_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:01:21.14826+00:00
-- url     : https://prove2.me/submissions/bad9df53-020b-4f23-8826-288f3fdcb7bd

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : sumFin f ≤ sumFin g := by
  induction n with
  | zero => unfold sumFin; omega
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega
