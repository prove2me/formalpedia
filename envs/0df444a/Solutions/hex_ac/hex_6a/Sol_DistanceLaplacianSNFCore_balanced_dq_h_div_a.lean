-- Prove2me | solution 1 for DistanceLaplacianSNFCore.balanced_dq_h_div_a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:52:38.270387+00:00
-- url     : https://prove2.me/submissions/c538339c-9f9f-4697-993b-d760de00d502

theorem solution (k m : Nat) :
    Nat.gcd 4 (k + 1) ∣ (k + 1) * m - 4 := by
  have h4 : Nat.gcd 4 (k + 1) ∣ 4 := Nat.gcd_dvd_left 4 (k + 1)
  have hk1 : Nat.gcd 4 (k + 1) ∣ (k + 1) := Nat.gcd_dvd_right 4 (k + 1)
  have hkm : Nat.gcd 4 (k + 1) ∣ (k + 1) * m := Nat.dvd_trans hk1 (Nat.dvd_mul_right (k + 1) m)
  exact Nat.dvd_sub hkm h4
