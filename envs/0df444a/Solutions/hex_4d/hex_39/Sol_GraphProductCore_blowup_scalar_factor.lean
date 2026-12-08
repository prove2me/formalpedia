-- Prove2me | solution 1 for GraphProductCore.blowup_scalar_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:37:30.288854+00:00
-- url     : https://prove2.me/submissions/fd188c02-4512-4d41-b565-80c65ba3d28c

theorem solution (a m : Nat) :
    a * (m * m) = a * m * m := by
  rw [Nat.mul_assoc]
