-- Prove2me | solution 1 for TwinModuleCore.split_gcd_dvd_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:19:18.170824+00:00
-- url     : https://prove2.me/submissions/d65040a5-9ff5-480a-abbe-f681f2a53002

theorem solution (a b : Nat) :
    Nat.gcd a b ∣ a :=
  Nat.gcd_dvd_left a b
