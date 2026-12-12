-- Prove2me | solution 1 for WalshScramble.sumInt_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:34:31.429633+00:00
-- url     : https://prove2.me/submissions/bc86cc32-d826-404f-8210-40e6afd61dea

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (m : Nat) (f g : Nat → Int) (h : ∀ i, i < m → f i = g i) :
    sumInt m f = sumInt m g := by
  induction m with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
