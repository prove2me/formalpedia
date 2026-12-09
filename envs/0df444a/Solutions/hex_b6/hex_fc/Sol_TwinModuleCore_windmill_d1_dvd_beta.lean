-- Prove2me | solution 1 for TwinModuleCore.windmill_d1_dvd_beta
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:21:43.119533+00:00
-- url     : https://prove2.me/submissions/8f2e6616-0a9b-4f5f-8ae5-f7072bb3505f

theorem solution (c r m : Nat) :
    Nat.gcd (c + m) (r - 1) ∣ (c + m) :=
  Nat.gcd_dvd_left _ _
