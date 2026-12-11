-- Prove2me | solution 2 for QuantumAllostery.T22_notch_initial_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:18:33.232813+00:00
-- url     : https://prove2.me/submissions/6ea72307-cd9d-48d1-bd8e-64bfff1f6423

theorem solution (R al s12 : Int) :
    (1 + R) * (s12 - al * R) - R =
    -(R * R * al) - R * al + R * s12 - R + s12 := by
  simp only [Int.add_mul, Int.mul_sub, Int.one_mul]
  have h1 : R * (al * R) = R * R * al := by ac_rfl
  have h2 : al * R = R * al := by ac_rfl
  rw [h1, h2]
  omega
