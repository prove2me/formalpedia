-- Prove2me | solution 1 for HammingJohnsonCore.johnson_ct_dvd_nct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:32:24.582108+00:00
-- url     : https://prove2.me/submissions/c448eb40-de56-440e-a502-a4bb9bf55ec4

theorem solution (n c t : Nat) :
    (c * t) ∣ (n * (c * t)) :=
  Nat.dvd_mul_left (c * t) n
