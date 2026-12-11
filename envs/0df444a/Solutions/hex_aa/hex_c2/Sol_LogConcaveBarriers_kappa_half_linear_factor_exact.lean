-- Prove2me | solution 1 for LogConcaveBarriers.kappa_half_linear_factor_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:40:35.209234+00:00
-- url     : https://prove2.me/submissions/5e82dc01-38c5-4e52-9c22-1dff4cb53cd9

theorem solution (a w : Int) :
    (6 * a * a * w - 4 * a * (1 - a) * (1 - 3 * w) - 3 * (1 - a) * (1 - a) * (1 - 2 * w) =
      6 * w - (3 - 2 * a - a * a)) ∧
    (2 * (6 * w - (3 - 2 * a - a * a)) = (12 * w - 5 + 4 * a) + (2 * a * a - 1)) := by
  constructor
  · simp only [Int.sub_mul, Int.mul_sub, Int.mul_one]
    have h1 : 4 * a * (3 * w) = 12 * (a * w) := by ac_rfl
    have h2 : 4 * a * a * (3 * w) = 12 * (a * a * w) := by ac_rfl
    have h3 : 3 * (2 * w) = 6 * w := by ac_rfl
    have h4 : 3 * a * (2 * w) = 6 * (a * w) := by ac_rfl
    have h5 : 3 * a * a * (2 * w) = 6 * (a * a * w) := by ac_rfl
    have h6 : 4 * a * a = 4 * (a * a) := by ac_rfl
    have h7 : 3 * a * a = 3 * (a * a) := by ac_rfl
    have h8 : 6 * a * a * w = 6 * (a * a * w) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    omega
  · simp only [Int.mul_sub]
    have h1 : 2 * a * a = 2 * (a * a) := by ac_rfl
    have h2 : 2 * (6 * w) = 12 * w := by ac_rfl
    have h3 : 2 * (2 * a) = 4 * a := by ac_rfl
    rw [h1, h2, h3]
    omega
