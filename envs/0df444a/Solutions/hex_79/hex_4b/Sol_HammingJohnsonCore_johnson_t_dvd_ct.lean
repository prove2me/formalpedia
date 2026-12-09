-- Prove2me | solution 1 for HammingJohnsonCore.johnson_t_dvd_ct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:32:08.073068+00:00
-- url     : https://prove2.me/submissions/589256a4-732b-4101-aadb-a4045fe937d8

theorem solution (c t : Nat) :
    t ∣ (c * t) :=
  Nat.dvd_mul_left t c
