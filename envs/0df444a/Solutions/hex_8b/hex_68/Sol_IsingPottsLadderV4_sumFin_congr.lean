-- Prove2me | solution 1 for IsingPottsLadderV4.sumFin_congr
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:40:26.625614+00:00
-- url     : https://prove2.me/submissions/700fd0c7-e0f3-41ec-83bb-a106c23a8cfd

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumFin f m = sumFin g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumFin, sumFin, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
