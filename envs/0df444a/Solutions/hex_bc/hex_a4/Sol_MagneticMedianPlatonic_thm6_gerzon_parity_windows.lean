-- Prove2me | solution 1 for MagneticMedianPlatonic.thm6_gerzon_parity_windows
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:00:44.89994+00:00
-- url     : https://prove2.me/submissions/71e3ddf2-94db-4916-a343-2e812e9e8a54

theorem solution (r : Int) (hr : 4 ≤ r) :
    (2 * 2 + 1 > 2 * (2 + 1) / 2) ∧
    (2 * 2 + 1 > 2 * 2) ∧
    (2 * 2 + 1 ≤ 2 * 2 * 2 - 2) ∧
    (2 * 3 + 1 > 3 * (3 + 1) / 2) ∧
    (2 * 3 + 1 ≤ 3 * 3) ∧
    (2 * (2 * r + 1) ≤ r * (r + 1)) := by
  have hge4 : 2 * (2 * r + 1) ≤ r * (r + 1) := by
    have hfac : r * (r + 1) - 2 * (2 * r + 1) = (r - 4) * (r + 1) + 2 := by
      simp only [Int.mul_add, Int.sub_mul, Int.mul_one]
      omega
    have hnn : 0 ≤ (r - 4) * (r + 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, hge4⟩
