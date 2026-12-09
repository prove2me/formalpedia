-- Prove2me | solution 1 for LineSubdivisionCore.kn_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:45:28.623731+00:00
-- url     : https://prove2.me/submissions/33361918-3fca-487d-bece-ae3e0eaf9b1b

theorem solution (n : Nat) (hn : 5 ≤ n) :
    4 * n ≤ n * (n - 1) := by
  have h : 4 ≤ n - 1 := by omega
  calc
    4 * n = n * 4 := by rw [Nat.mul_comm]
    _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h
