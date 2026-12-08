-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.triangular_line_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:39:53.262884+00:00
-- url     : https://prove2.me/submissions/45341bfd-beb4-45ab-88f0-a83bbf6e51e1

theorem solution (a : Nat) (ha : 1 <= a) :
    a * (a - 1) + a = a * a := by
  calc
    a * (a - 1) + a = a * (a - 1) + a * 1 := by simp [Nat.mul_one]
    _ = a * (a - 1 + 1) := (Nat.mul_add a (a - 1) 1).symm
    _ = a * a := by rw [Nat.sub_add_cancel ha]
