-- Prove2me | solution 1 for GromovDistanceSNFCore.uniform_odd_cactus_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:07:59.384425+00:00
-- url     : https://prove2.me/submissions/2bf9de76-c847-4600-b05e-a77f8ebdee11

theorem solution (k b : Nat) :
    (2 * k + 1) ∣ b * k * (k + 1) * (2 * k + 1) :=
  Nat.dvd_mul_left (2 * k + 1) (b * k * (k + 1))
