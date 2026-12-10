-- Prove2me | solution 1 for SpectralBraess.young_laplacian_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:04:33.241778+00:00
-- url     : https://prove2.me/submissions/6a6f9585-5f8b-4b36-b46c-61c35b516ea7

theorem solution (x y p q : Int) :
    p * (p + q) * ((x - y) * (x - y)) + q * (2 * p + q) * (x * x) - p * q * (x * x + y * y) =
    ((p + q) * x - p * y) * ((p + q) * x - p * y) := by
  have hxy : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  rw [hxy]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : p * p * (2 * (x * y)) = 2 * (p * p * (x * y)) := by ac_rfl
  have e2 : p * q * (2 * (x * y)) = 2 * (p * q * (x * y)) := by ac_rfl
  have e3 : q * (2 * p) * (x * x) = 2 * (p * q * (x * x)) := by ac_rfl
  have e4 : p * x * (p * x) = p * p * (x * x) := by ac_rfl
  have e5 : p * x * (q * x) = p * q * (x * x) := by ac_rfl
  have e6 : q * x * (p * x) = p * q * (x * x) := by ac_rfl
  have e7 : q * x * (q * x) = q * q * (x * x) := by ac_rfl
  have e8 : p * x * (p * y) = p * p * (x * y) := by ac_rfl
  have e9 : q * x * (p * y) = p * q * (x * y) := by ac_rfl
  have e10 : p * y * (p * x) = p * p * (x * y) := by ac_rfl
  have e11 : p * y * (q * x) = p * q * (x * y) := by ac_rfl
  have e12 : p * y * (p * y) = p * p * (y * y) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  omega
