-- Prove2me | solution 1 for TwinModuleCore.split_gcd_dvd_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:19:34.71536+00:00
-- url     : https://prove2.me/submissions/fb284d23-303a-47eb-bb03-c61fe484995d

theorem solution (a b : Nat) :
    Nat.gcd a b ∣ (a + b) :=
  Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
