-- Prove2me | solution 1 for TwinModuleCore.windmill_d1_dvd_g2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:21:26.482882+00:00
-- url     : https://prove2.me/submissions/a7bf00fc-b04b-4a8d-8c25-e0532479a441

theorem solution (c r m : Nat) :
    Nat.gcd (c + m) (r - 1) ∣ Nat.gcd (c + m) (c * (r - 1)) := by
  apply Nat.dvd_gcd
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) c
