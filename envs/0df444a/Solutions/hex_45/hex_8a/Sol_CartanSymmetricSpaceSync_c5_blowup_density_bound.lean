-- Prove2me | solution 1 for CartanSymmetricSpaceSync.c5_blowup_density_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:40:58.418502+00:00
-- url     : https://prove2.me/submissions/174dce20-9d88-496b-8aab-350c8ca57b90

theorem solution (m K : Int) (hgt : K < m) :
    (3 * K - 1) * (5 * m) < 5 * K * (3 * m - 1) := by
  have h1 : (3 * K - 1) * (5 * m) = 15 * (K * m) - 5 * m := by
    rw [Int.sub_mul, Int.one_mul]
    have hkm : 3 * K * (5 * m) = 15 * (K * m) := by
      calc 3 * K * (5 * m) = 3 * (K * (5 * m)) := by rw [Int.mul_assoc]
        _ = 3 * (5 * (K * m)) := by
              rw [← Int.mul_assoc K 5 m, Int.mul_comm K 5, Int.mul_assoc 5 K m]
        _ = (3 * 5) * (K * m) := by rw [← Int.mul_assoc]
        _ = 15 * (K * m) := by rfl
    omega
  have h2 : 5 * K * (3 * m - 1) = 15 * (K * m) - 5 * K := by
    rw [Int.mul_sub, Int.mul_one]
    have hkm : 5 * K * (3 * m) = 15 * (K * m) := by
      calc 5 * K * (3 * m) = 5 * (K * (3 * m)) := by rw [Int.mul_assoc]
        _ = 5 * (3 * (K * m)) := by
              rw [← Int.mul_assoc K 3 m, Int.mul_comm K 3, Int.mul_assoc 3 K m]
        _ = (5 * 3) * (K * m) := by rw [← Int.mul_assoc]
        _ = 15 * (K * m) := by rfl
    omega
  omega
