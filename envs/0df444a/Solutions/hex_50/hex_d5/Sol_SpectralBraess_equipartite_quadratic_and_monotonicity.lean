-- Prove2me | solution 1 for SpectralBraess.equipartite_quadratic_and_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:07:41.937767+00:00
-- url     : https://prove2.me/submissions/e69bd8a7-4696-428d-a3d3-39c5368f56c5

theorem solution (r m lam : Int) :
    (2 * (r + 1) * (1 - lam) + (r * (1 - lam) + (m - 2)) * (r - (r + 1) * lam) =
      r * (r + 1) * (lam * lam) - (r * r + 2 * (r + 1) + (r + 1) * (r + m - 2)) * lam +
      (2 * (r + 1) + r * (r + m - 2))) ∧
    ((r * (r + 1) * (lam * lam) - (r * r + 2 * (r + 1) + (r + 1) * (r + m - 2)) * lam +
      (2 * (r + 1) + r * (r + m - 2))) -
     (r * (r + 1) * (lam * lam) - (3 * r * r + 2 * r) * lam + (2 * r * r + 2)) =
      (r - m) * ((r + 1) * lam - r)) := by
  constructor
  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
    have h1 : r * lam * (r * lam) = r * r * (lam * lam) := by ac_rfl
    have h2 : r * lam * lam = r * (lam * lam) := by ac_rfl
    have h3 : r * lam * r = r * r * lam := by ac_rfl
    have h4 : r * (r * lam) = r * r * lam := by ac_rfl
    have h5 : m * (r * lam) = r * m * lam := by ac_rfl
    have h7 : m * r = r * m := by ac_rfl
    have h8 : r * 2 * lam = 2 * (r * lam) := by ac_rfl
    have h10 : 2 * r * lam = 2 * (r * lam) := by ac_rfl
    have h12 : r * 2 = 2 * r := by ac_rfl
    rw [h1, h2, h3, h4, h5, h7, h8, h10, h12]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
    have h1 : r * (r * lam) = r * r * lam := by ac_rfl
    have h2 : m * (r * lam) = r * m * lam := by ac_rfl
    have h4 : m * r = r * m := by ac_rfl
    have h5 : r * 2 * lam = 2 * (r * lam) := by ac_rfl
    have h6 : 2 * r * lam = 2 * (r * lam) := by ac_rfl
    have h7 : 3 * r * r * lam = 3 * (r * r * lam) := by ac_rfl
    have h8 : 2 * r * r = 2 * (r * r) := by ac_rfl
    have h9 : r * 2 = 2 * r := by ac_rfl
    rw [h1, h2, h4, h5, h6, h7, h8, h9]
    omega
