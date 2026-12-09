-- Prove2me | solution 1 for SignlessIncidenceSNFCore.uniform_flower_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:06:51.733603+00:00
-- url     : https://prove2.me/submissions/a3117c4d-ba8f-4ab2-ae3e-9ca5fe137568

theorem solution (b L : Nat) :
    L ∣ 4 * b * L :=
  Nat.dvd_mul_left L (4 * b)
