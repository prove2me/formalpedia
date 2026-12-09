-- Prove2me | solution 1 for DistanceLaplacianSNFCore.balanced_dq_h_div_H
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:53:01.043928+00:00
-- url     : https://prove2.me/submissions/d8e0f225-808d-471e-8c23-0a41145fcf9b

theorem solution (k m : Nat) :
    Nat.gcd 4 (k + 1) ∣ Nat.gcd 4 ((k + 1) * m) := by
  apply Nat.dvd_gcd
  · exact Nat.gcd_dvd_left 4 (k + 1)
  · exact Nat.dvd_trans (Nat.gcd_dvd_right 4 (k + 1)) (Nat.dvd_mul_right (k + 1) m)
