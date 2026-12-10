-- Prove2me | solution 1 for SpectralBraess.degeneracy_lambda_refinement_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:05:23.113358+00:00
-- url     : https://prove2.me/submissions/180ead02-8e2d-4bb3-91cb-a1d7877428b7

theorem solution (r d lam C : Int) :
    (r * C - r - 2 * d) * (C - lam) - d * lam =
    ((r * C - r - 2 * d) * (C - 1) - d) + (1 - lam) * (r * C - r - d) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  have e1 : lam * (r * C) = r * C * lam := by ac_rfl
  have e2 : lam * r = r * lam := Int.mul_comm lam r
  have e3 : lam * d = d * lam := Int.mul_comm lam d
  have e4 : 2 * d * lam = 2 * (d * lam) := by ac_rfl
  rw [e1, e2, e3, e4]
  omega
