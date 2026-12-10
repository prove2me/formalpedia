-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.simplex_and_based_bounds_d4_to_d7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:36:25.644218+00:00
-- url     : https://prove2.me/submissions/a804f469-221e-4083-b783-35c9a49c0e74

theorem solution
    (S4 S5 S6 b4 b5 b6 b7 : Nat)
    (hS4 : S4 < 24) (hS5 : S5 < 48) (hS6 : S6 < 96)
    (hb4 : b4 < 12) (hb5 : b5 < 24) (hb6 : b6 < 48) (hb7 : b7 < 96) :
    S4 ≤ 23 ∧ S5 ≤ 47 ∧ S6 ≤ 95 ∧ b4 ≤ 11 ∧ b5 ≤ 23 ∧ b6 ≤ 47 ∧ b7 ≤ 95 :=
  ⟨Nat.le_of_lt_succ hS4, Nat.le_of_lt_succ hS5, Nat.le_of_lt_succ hS6,
   Nat.le_of_lt_succ hb4, Nat.le_of_lt_succ hb5, Nat.le_of_lt_succ hb6, Nat.le_of_lt_succ hb7⟩
