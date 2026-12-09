-- Prove2me | solution 1 for KoszulWordleCore.sumFinInt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:11:04.149021+00:00
-- url     : https://prove2.me/submissions/f86a8e68-00d3-4485-9b51-0746e4979264

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution {m : Nat} (f : Fin m → Int) (h : ∀ i, f i = 0) : sumFinInt f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumFinInt; rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last m)]; omega
