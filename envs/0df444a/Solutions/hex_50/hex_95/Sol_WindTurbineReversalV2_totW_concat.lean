-- Prove2me | solution 1 for WindTurbineReversalV2.totW_concat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:07:41.583202+00:00
-- url     : https://prove2.me/submissions/487224bb-fb6e-4cfb-80f3-1b88614d2889

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w1 w2 : Nat → Int) (n1 n2 : Nat) :
    totW (concatSeq w1 w2 n1) (n1 + n2) = totW w1 n1 + totW w2 n2 := by
  have h1 : ∀ k, k ≤ n1 → totW (concatSeq w1 w2 n1) k = totW w1 k := by
    intro k
    induction k with
    | zero => intro _; simp [totW]
    | succ k ih =>
      intro hk
      simp only [totW, ih (by omega), concatSeq, if_pos (show k < n1 by omega)]
  induction n2 with
  | zero => simp [totW, h1 n1 (Nat.le_refl _)]
  | succ n2 ih =>
    rw [← Nat.add_assoc]
    simp only [totW, ih, concatSeq, if_neg (show ¬ (n1 + n2 < n1) by omega), Nat.add_sub_cancel_left]
    omega
