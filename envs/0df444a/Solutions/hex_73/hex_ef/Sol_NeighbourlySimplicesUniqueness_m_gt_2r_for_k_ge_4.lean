-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.m_gt_2r_for_k_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:35:12.910259+00:00
-- url     : https://prove2.me/submissions/dd6b70dc-19c6-4544-8b8a-7c30e96948ff

theorem solution (g m r : Nat) (hg : g ≥ 12) (hr : r ≥ 1)
    (hbal : (g - 2) * m + 24 ≥ (g - 2) * (10 * r)) : m > 2 * r := by
  have hge : (g - 2) * (8 * r) ≥ 10 * 8 :=
    Nat.mul_le_mul (Nat.le_sub_of_add_le hg) (Nat.mul_le_mul_left 8 hr)
  have hsplit : (g - 2) * (10 * r) = (g - 2) * (2 * r) + (g - 2) * (8 * r) := by
    rw [← Nat.mul_add, ← Nat.add_mul]
  have hlt : (g - 2) * (2 * r) + 24 < (g - 2) * (2 * r) + (g - 2) * (8 * r) :=
    Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 24 < 10 * 8) hge) _
  have hlt2 : (g - 2) * (2 * r) + 24 < (g - 2) * m + 24 :=
    Nat.lt_of_lt_of_le (hsplit ▸ hlt) hbal
  have hlt3 : (g - 2) * (2 * r) < (g - 2) * m := Nat.lt_of_add_lt_add_right hlt2
  exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (Nat.mul_le_mul_left (g - 2) h) hlt3)
