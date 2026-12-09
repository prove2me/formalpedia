-- Prove2me | solution 1 for SignlessIncidenceSNFCore.turan_q_div_step1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:04:47.80168+00:00
-- url     : https://prove2.me/submissions/60a48fd4-9380-4f5b-811e-cca699dee6a8

theorem solution (a m : Nat) :
    (a - 1) ∣ (a - 1) * m :=
  Nat.dvd_mul_right (a - 1) m
