-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_a2_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:30:29.527373+00:00
-- url     : https://prove2.me/submissions/341a35b5-2abf-4f54-890f-0d56cde87061

theorem solution (q : Int) :
    (-2 : Int) * (-4) - (-2 * q) * (-2) = -4 * (q - 2) := by
  have h1 : (-2 * q) * (-2) = 4 * q := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm (2 * q) 2, ← Int.mul_assoc]
    rfl
  have h2 : (-4 : Int) * (q - 2) = -4 * q + 8 := by
    rw [Int.mul_sub]
    omega
  omega
