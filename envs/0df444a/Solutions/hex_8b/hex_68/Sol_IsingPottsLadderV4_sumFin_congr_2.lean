-- Prove2me | solution 2 for IsingPottsLadderV4.sumFin_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:42:06.76718+00:00
-- url     : https://prove2.me/submissions/94ecaf9f-deb6-4d0f-b364-8ed56bd23b08

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumFin f m = sumFin g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]
