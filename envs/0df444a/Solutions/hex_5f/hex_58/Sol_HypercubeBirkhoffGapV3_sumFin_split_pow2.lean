-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_split_pow2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:31:38.47956+00:00
-- url     : https://prove2.me/submissions/a8886a81-4e48-4089-8bd3-33e4dc5186ed

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (f : Nat → Int) (m : Nat) :
    sumFin f (2 * m) = sumFin f m + sumFin (fun k => f (k + m)) m := by
  have : ∀ n, sumFin f (m + n) = sumFin f m + sumFin (fun k => f (k + m)) n := by
    intro n
    induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      show sumFin f (m + n) + f (m + n) = _ 
      rw [ih]; show _ = _ + (sumFin (fun k => f (k + m)) n + f (n + m))
      rw [Nat.add_comm n m]; omega
  rw [Nat.two_mul]; exact this m

