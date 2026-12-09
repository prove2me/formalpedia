-- Prove2me | solution 1 for CartanSymmetricSpaceSync.circulant_blowup_density_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:42:43.176944+00:00
-- url     : https://prove2.me/submissions/49890024-9634-43e0-bbb2-ee29246895f3

theorem solution (N s m : Int) :
    N * ((2 * s + 1) * m - 1) = (2 * s + 1) * (N * m) - N := by
  rw [Int.mul_sub, Int.mul_one]
  have h : N * ((2 * s + 1) * m) = (2 * s + 1) * (N * m) := by
    rw [← Int.mul_assoc, Int.mul_comm N (2 * s + 1), Int.mul_assoc]
  rw [h]
