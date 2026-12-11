-- Prove2me | solution 1 for Airr_9X9R25.quot_eps0_no_collapse_from_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:31:33.705211+00:00
-- url     : https://prove2.me/submissions/c2ef03f9-bd82-45f4-8a34-74c0db9dc7b8

theorem solution (a k N : Nat) (ha : 1 ≤ a) (hk : k + 3 ≤ N) :
    2 * (a - 1) * (2 * N - 2 - k) ≠ a * N := by
  intro heq
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · simp at heq
    omega
  · have hmid : N + 1 ≤ 2 * N - 2 - k := by omega
    have h1 : 2 * (a - 1) * (N + 1) ≤ 2 * (a - 1) * (2 * N - 2 - k) :=
      Nat.mul_le_mul_left (2 * (a - 1)) hmid
    have h2 : 2 * (a - 1) * (N + 1) = 2 * (a - 1) * N + 2 * (a - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hlin : a ≤ 2 * (a - 1) := by omega
    have h3 : a * N ≤ 2 * (a - 1) * N := Nat.mul_le_mul_right N hlin
    omega
