-- Prove2me | solution 1 for BrauerEPRMatching.pure_matching_regime_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:01:09.457118+00:00
-- url     : https://prove2.me/submissions/0395c7e0-1aab-4860-8584-eff34876f577

theorem solution (d r_num r_den : Int)
    (hd : 2 ≤ d) (hr : r_den ≤ r_num * (d + 1)) :
    (d + 1) * (r_den + (d - 1) * r_num) ≤ 2 * (r_den + (d * d - 1) * r_num) := by
  have hdd : d * d - 1 = (d - 1) * (d + 1) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  have hA : (d + 1) * (r_den + (d - 1) * r_num)
      = (d + 1) * r_den + (d - 1) * (r_num * (d + 1)) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (d + 1) (d - 1), Int.mul_assoc, Int.mul_comm (d + 1) r_num]
  have hB : 2 * (r_den + (d * d - 1) * r_num)
      = 2 * r_den + 2 * ((d - 1) * (r_num * (d + 1))) := by
    rw [hdd, Int.mul_add, Int.mul_assoc (d - 1) (d + 1) r_num, Int.mul_comm (d + 1) r_num]
  have h3 : (d - 1) * r_den = (d + 1) * r_den - 2 * r_den := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul]; omega
  have hd1 : 0 ≤ d - 1 := by omega
  have hge : 0 ≤ r_num * (d + 1) - r_den := by omega
  have hmul : 0 ≤ (d - 1) * (r_num * (d + 1) - r_den) := Int.mul_nonneg hd1 hge
  rw [Int.mul_sub] at hmul
  omega
