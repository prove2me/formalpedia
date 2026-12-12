-- Prove2me | solution 2 for WalshScramble.sumInt_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:34:50.76491+00:00
-- url     : https://prove2.me/submissions/1ec91730-1ae5-4832-886f-afec247c4094

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (m : Nat) (f g : Nat → Int) (h : ∀ i, i < m → f i = g i) :
    sumInt m f = sumInt m g := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
