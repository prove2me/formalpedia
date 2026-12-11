-- Prove2me | solution 1 for LogConcaveBarriers.pareto_kappa_neg1_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:41:47.918153+00:00
-- url     : https://prove2.me/submissions/c296b244-42b5-45c3-8234-5001fde1f1d6

theorem solution (th y : Int) :
    (2 * (2 - th * y) + th * y * (2 - th * y) + th * th * (y * y) = 4) ∧
    ((1 + th) * (2 - th) = 2 + th * (1 - th)) := by
  constructor
  · simp only [Int.mul_sub]
    have h1 : th * y * (th * y) = th * th * (y * y) := by ac_rfl
    have h2 : th * y * 2 = 2 * (th * y) := by ac_rfl
    rw [h1, h2]
    omega
  · simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
