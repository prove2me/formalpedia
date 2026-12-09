-- Prove2me | solution 1 for YangMillsClassGapCore.product_gap_min_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:35:14.516547+00:00
-- url     : https://prove2.me/submissions/1b8130d1-5ba5-4435-9e80-248c3354a616

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution
    (c1 c2 : Nat → Nat) (g1 g2 n1 m1 : Nat)
    (hc1_zero : c1 0 = 0) (hc2_zero : c2 0 = 0)
    (hc1_min : ∀ n, 1 ≤ n → g1 ≤ c1 n)
    (hc2_min : ∀ m, 1 ≤ m → g2 ≤ c2 m)
    (_hn1 : 1 ≤ n1) (_hm1 : 1 ≤ m1)
    (hc1_att : c1 n1 = g1) (hc2_att : c2 m1 = g2) :
    (∀ n m, (n ≠ 0 ∨ m ≠ 0) → Nat.min g1 g2 ≤ c1 n + c2 m)
    ∧ (c1 n1 + c2 0 = Nat.min g1 g2 ∨ c1 0 + c2 m1 = Nat.min g1 g2) := by
  constructor
  · intro n m hne
    rcases hne with hn | hm
    · have h1 : 1 ≤ n := by omega
      have hg1 := hc1_min n h1
      have hmin : Nat.min g1 g2 ≤ g1 := Nat.min_le_left g1 g2
      omega
    · have h2 : 1 ≤ m := by omega
      have hg2 := hc2_min m h2
      have hmin : Nat.min g1 g2 ≤ g2 := Nat.min_le_right g1 g2
      omega
  · by_cases hle : g1 ≤ g2
    · left
      rw [hc1_att, hc2_zero, Nat.add_zero]
      exact (Nat.min_eq_left hle).symm
    · right
      rw [hc1_zero, hc2_att, Nat.zero_add]
      have hge : g2 ≤ g1 := by omega
      exact (Nat.min_eq_right hge).symm
