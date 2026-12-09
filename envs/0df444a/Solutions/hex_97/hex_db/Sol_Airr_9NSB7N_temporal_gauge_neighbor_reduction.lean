-- Prove2me | solution 1 for Airr_9NSB7N.temporal_gauge_neighbor_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:05:39.455545+00:00
-- url     : https://prove2.me/submissions/9237bae6-eb04-4bcb-aa1f-5412dd898575

theorem solution (m : Nat) :
    (6 * m + 2) + 4 = 6 * (m + 1) /\ 6 * m + 2 < 6 * (m + 1) := by
  have h1 : 6 * (m + 1) = 6 * m + 6 := Nat.mul_add 6 m 1
  have h2 : (6 * m + 2) + 4 = 6 * m + (2 + 4) := Nat.add_assoc (6 * m) 2 4
  have heq : (6 * m + 2) + 4 = 6 * (m + 1) := Eq.trans h2 (Eq.symm h1)
  have hlt : 6 * m + 2 < 6 * m + 6 := Nat.add_lt_add_left (by decide : 2 < 6) (6 * m)
  exact And.intro heq (Eq.subst (motive := fun z => 6 * m + 2 < z) (Eq.symm h1) hlt)
