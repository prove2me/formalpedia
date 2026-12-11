-- Prove2me | solution 2 for WindTurbineReversalV2.totW_concat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:23:19.932925+00:00
-- url     : https://prove2.me/submissions/21f3da05-a2eb-4421-81cf-0416649e5d31

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w1 w2 : Nat → Int) (n1 n2 : Nat) :
    totW (concatSeq w1 w2 n1) (n1 + n2) = totW w1 n1 + totW w2 n2 := by
  induction n2 with
  | zero =>
    simp only [Nat.add_zero, totW, Int.add_zero]
    have haux : ∀ m, m ≤ n1 → totW (concatSeq w1 w2 n1) m = totW w1 m := by
      intro m hm
      induction m with
      | zero => simp [totW]
      | succ m ih =>
        simp only [totW, concatSeq, ih (by omega)]
        have hlt : m < n1 := by omega
        simp [hlt]
    exact haux n1 (Nat.le_refl n1)
  | succ n2 ih =>
    have hidx : n1 + (n2 + 1) = (n1 + n2) + 1 := by omega
    rw [hidx]
    simp only [totW, ih, concatSeq]
    have hnot : ¬ (n1 + n2 < n1) := by omega
    have hsub : n1 + n2 - n1 = n2 := by omega
    simp only [hnot, ↓reduceIte, hsub]
    omega
