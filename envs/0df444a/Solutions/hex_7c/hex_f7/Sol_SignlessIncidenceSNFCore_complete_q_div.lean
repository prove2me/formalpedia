-- Prove2me | solution 1 for SignlessIncidenceSNFCore.complete_q_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:05:49.11469+00:00
-- url     : https://prove2.me/submissions/26c62bd6-05f6-4e75-ba68-e2f808c2d0b9

theorem solution (a : Nat) :
    (a - 2) ∣ 2 * (a - 1) * (a - 2) :=
  Nat.dvd_mul_left (a - 2) (2 * (a - 1))
