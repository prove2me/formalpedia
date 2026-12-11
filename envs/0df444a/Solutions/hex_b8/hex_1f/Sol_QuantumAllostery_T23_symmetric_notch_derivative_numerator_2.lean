-- Prove2me | solution 2 for QuantumAllostery.T23_symmetric_notch_derivative_numerator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:18:44.626292+00:00
-- url     : https://prove2.me/submissions/99edc826-f08c-4bdc-b3d5-6c5e4528a147

theorem solution (x R al : Int) :
    (2 * al * x + al) * (2 * al * (x * x) + (1 + 2 * al + R * al) * x + (1 + 2 * R)) -
    (al * (x * x) + al * x + R) * (4 * al * x + (1 + 2 * al + R * al)) =
    al * (R * al + 1) * (x * x) + 2 * al * x - (R * R * al + R - al) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  have h3a : 2 * al * x * (2 * al * (x * x)) = 4 * ((al * al) * (x * x * x)) := by ac_rfl
  have h3b : al * (x * x) * (4 * al * x) = 4 * ((al * al) * (x * x * x)) := by ac_rfl
  have h2a : 2 * al * x * x = 2 * (al * (x * x)) := by ac_rfl
  have h2b : 2 * al * x * (2 * al * x) = 4 * ((al * al) * (x * x)) := by ac_rfl
  have h2c : 2 * al * x * (R * al * x) = 2 * (R * ((al * al) * (x * x))) := by ac_rfl
  have h2d : al * (2 * al * (x * x)) = 2 * ((al * al) * (x * x)) := by ac_rfl
  have h2e : al * (x * x) * (2 * al) = 2 * ((al * al) * (x * x)) := by ac_rfl
  have h2f : al * (x * x) * (R * al) = R * ((al * al) * (x * x)) := by ac_rfl
  have h2g : al * x * (4 * al * x) = 4 * ((al * al) * (x * x)) := by ac_rfl
  have h2h : al * (R * al) * (x * x) = R * ((al * al) * (x * x)) := by ac_rfl
  have h1a : 2 * al * x * (2 * R) = 4 * (R * (al * x)) := by ac_rfl
  have h1b : al * (2 * al * x) = 2 * ((al * al) * x) := by ac_rfl
  have h1c : al * (R * al * x) = R * ((al * al) * x) := by ac_rfl
  have h1d : al * x * (2 * al) = 2 * ((al * al) * x) := by ac_rfl
  have h1e : al * x * (R * al) = R * ((al * al) * x) := by ac_rfl
  have h1f : R * (4 * al * x) = 4 * (R * (al * x)) := by ac_rfl
  have h0a : al * (2 * R) = 2 * (R * al) := by ac_rfl
  have h0b : R * (2 * al) = 2 * (R * al) := by ac_rfl
  have h0c : R * (R * al) = R * R * al := by ac_rfl
  have h1g : 2 * al * x = 2 * (al * x) := by ac_rfl
  rw [h3a, h3b, h2a, h2b, h2c, h2d, h2e, h2f, h2g, h2h, h1a, h1b, h1c, h1d, h1e, h1f, h0a, h0b, h0c, h1g]
  omega
