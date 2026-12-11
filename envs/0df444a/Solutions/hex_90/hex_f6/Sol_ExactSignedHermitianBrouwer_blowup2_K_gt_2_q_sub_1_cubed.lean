-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.blowup2_K_gt_2_q_sub_1_cubed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:07:41.603163+00:00
-- url     : https://prove2.me/submissions/dd085f8e-e787-46ab-bfcd-365bb891e037

theorem solution (q : Int) (hq : 1 <= q) :
    let n_q := q * q * q + 1
    let r_q := q * q - q + 1
    2 * (q - 1) * (q - 1) * (q - 1) < 2 * n_q - r_q := by
  dsimp only
  have hsq : (q - 1) * (q - 1) = q * q - 2 * q + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  have hcub : (q - 1) * (q - 1) * (q - 1) = q * q * q - 3 * (q * q) + 3 * q - 1 := by
    rw [hsq, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.one_mul]
    have m1 : 2 * q * q = 2 * (q * q) := Int.mul_assoc 2 q q
    omega
  have h2cub : 2 * (q - 1) * (q - 1) * (q - 1) =
      2 * (q * q * q) - 6 * (q * q) + 6 * q - 2 := by
    have hassoc : 2 * (q - 1) * (q - 1) * (q - 1) =
        2 * ((q - 1) * (q - 1) * (q - 1)) := by
      rw [Int.mul_assoc 2 (q - 1) (q - 1), Int.mul_assoc 2 ((q - 1) * (q - 1)) (q - 1)]
    rw [hassoc, hcub]
    omega
  have hqq : q <= q * q := by
    have h := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 <= q)
    rw [Int.one_mul] at h
    exact h
  omega
