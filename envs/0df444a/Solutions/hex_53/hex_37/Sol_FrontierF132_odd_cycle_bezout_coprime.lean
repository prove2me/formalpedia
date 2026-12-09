-- Prove2me | solution 1 for FrontierF132.odd_cycle_bezout_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:58:07.695485+00:00
-- url     : https://prove2.me/submissions/dfd1accc-659f-4176-ac5e-fd37349cc9ec

theorem solution (m : Int) :
    (2 * m + 1) * (2 * m + 1) - 4 * (m * (m + 1)) = 1 := by
  have h0 : (2 * m) * (2 * m) = 4 * (m * m) := by
    calc
      (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Int.mul_assoc 2 m (2 * m)
      _ = 2 * ((2 * m) * m) := by rw [Int.mul_comm m (2 * m)]
      _ = 2 * (2 * (m * m)) := by rw [Int.mul_assoc 2 m m]
      _ = (2 * 2) * (m * m) := (Int.mul_assoc 2 2 (m * m)).symm
      _ = 4 * (m * m) := by omega
  have h1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, h0]
    omega
  have h2 : 4 * (m * (m + 1)) = 4 * (m * m) + 4 * m := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add]
  omega
