-- Prove2me | solution 1 for Antidistinguishability.gerzon_quadratic_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:51:33.929505+00:00
-- url     : https://prove2.me/submissions/82a28204-bad8-49c6-a77a-10f881a90ff5

theorem solution (S mu nu1 : Int)
    (hle : mu ≤ nu1) (hpeak : 2 * S ≤ 9 * (nu1 + mu)) :
    9 * (mu * mu) - 2 * S * mu + S * S
      ≤ 9 * (nu1 * nu1) - 2 * S * nu1 + S * S := by
  have id_eq : (9 * (nu1 * nu1) - 2 * S * nu1 + S * S) - (9 * (mu * mu) - 2 * S * mu + S * S)
      = (nu1 - mu) * (9 * (nu1 + mu) - 2 * S) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have p1 : nu1 * (9 * nu1) = 9 * (nu1 * nu1) := by ac_rfl
    have p2 : nu1 * (9 * mu) = 9 * (nu1 * mu) := by ac_rfl
    have p3 : nu1 * (2 * S) = 2 * S * nu1 := by ac_rfl
    have p4 : mu * (9 * nu1) = 9 * (nu1 * mu) := by ac_rfl
    have p5 : mu * (9 * mu) = 9 * (mu * mu) := by ac_rfl
    have p6 : mu * (2 * S) = 2 * S * mu := by ac_rfl
    rw [p1, p2, p3, p4, p5, p6]
    omega
  have hd : 0 ≤ nu1 - mu := by omega
  have hp : 0 ≤ 9 * (nu1 + mu) - 2 * S := by omega
  have hprod := Int.mul_nonneg hd hp
  omega
