-- Prove2me | solution 1 for MagneticMedianPlatonic.thm7_k5_quaternionic_exact_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:00:56.489879+00:00
-- url     : https://prove2.me/submissions/8ee2a1b8-2d95-4026-864e-a1d859dbf694

theorem solution (t : Int) :
    (2 * 2 + 5 * 5 + 5 * 5 = 54) ∧
    (t * t + 6 * t - 216 = (t - 12) * (t + 18)) ∧
    (3 * (12 * 12) = 8 * 54) ∧
    (18 * 18 = 6 * 54) ∧
    (3 * 12 + 2 * (-18) = 0) ∧
    (3 * (12 * 12) + 2 * ((-18) * (-18)) = 20 * 54) := by
  have hfac : t * t + 6 * t - 216 = (t - 12) * (t + 18) := by
    simp only [Int.sub_mul, Int.mul_add]
    have h1 : t * 18 = 18 * t := Int.mul_comm t 18
    omega
  exact ⟨by omega, hfac, by omega, by omega, by omega, by omega⟩
