-- Prove2me | solution 1 for TapeMulV2.newtonIsqrt_correct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:05:14.275897+00:00
-- url     : https://prove2.me/submissions/20b904df-441a-4346-bbb0-cb280accc578

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_ea.hex_f7.Thm_TapeMulV2_newtonIsqrtAux_correct

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N : Nat) :
    let r := newtonIsqrt N
    r * r ≤ N ∧ N < (r + 1) * (r + 1) := by
  unfold newtonIsqrt
  by_cases h0 : N = 0
  · subst h0; simp
  · simp only [h0, ite_false]
    have hpos : 0 < N := Nat.pos_of_ne_zero h0
    have hupper : ∀ r : Nat, r * r ≤ N → r ≤ N := by
      intro r hr
      by_cases hr0 : r = 0
      · omega
      · have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        calc r = r * 1 := (Nat.mul_one r).symm
          _ ≤ r * r := Nat.mul_le_mul_left r h1
          _ ≤ N := hr
    exact newtonIsqrtAux_correct N N hpos hpos hupper
