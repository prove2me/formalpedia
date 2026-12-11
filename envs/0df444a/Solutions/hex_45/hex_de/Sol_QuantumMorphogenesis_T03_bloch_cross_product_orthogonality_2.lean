-- Prove2me | solution 2 for QuantumMorphogenesis.T03_bloch_cross_product_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:18:20.82883+00:00
-- url     : https://prove2.me/submissions/94b3a075-b29c-4575-ab70-625032c8f2d5

theorem solution (rx ry rz wx wy wz : Int) :
    rx * (ry * wz - rz * wy) + ry * (rz * wx - rx * wz) + rz * (rx * wy - ry * wx) = 0 := by
  simp only [Int.mul_sub]
  have h1 : rx * (ry * wz) = ry * (rx * wz) := by ac_rfl
  have h2 : rx * (rz * wy) = rz * (rx * wy) := by ac_rfl
  have h3 : ry * (rz * wx) = rz * (ry * wx) := by ac_rfl
  rw [h1, h2, h3]
  omega
