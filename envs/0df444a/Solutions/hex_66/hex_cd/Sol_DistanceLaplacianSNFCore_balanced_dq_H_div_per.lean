-- Prove2me | solution 1 for DistanceLaplacianSNFCore.balanced_dq_H_div_per
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:52:49.667796+00:00
-- url     : https://prove2.me/submissions/22bdc279-5f79-470c-9df6-2556a2c12085

theorem solution (k m : Nat) (hge : 2 <= (k + 1) * m) :
    Nat.gcd 4 ((k + 1) * m) ∣ 2 * ((k + 1) * m - 2) := by
  have hrew : 2 * ((k + 1) * m - 2) = 2 * ((k + 1) * m) - 4 := by omega
  rw [hrew]
  have h4 : Nat.gcd 4 ((k + 1) * m) ∣ 4 := Nat.gcd_dvd_left 4 ((k + 1) * m)
  have hkm : Nat.gcd 4 ((k + 1) * m) ∣ (k + 1) * m := Nat.gcd_dvd_right 4 ((k + 1) * m)
  have h2km : Nat.gcd 4 ((k + 1) * m) ∣ 2 * ((k + 1) * m) := Nat.dvd_trans hkm (Nat.dvd_mul_left _ 2)
  exact Nat.dvd_sub h2km h4
