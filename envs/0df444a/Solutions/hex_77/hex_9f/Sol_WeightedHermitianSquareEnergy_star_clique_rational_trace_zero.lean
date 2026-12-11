-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.star_clique_rational_trace_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:52:51.368872+00:00
-- url     : https://prove2.me/submissions/8be3d6bf-e667-4fb1-8be8-23a695e3e5f9

theorem solution (m : Int) :
    (m * m * m - m) * (m * m + 1) = (m * m * m * m - 1) * m := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, Int.sub_mul, Int.one_mul]
  have h1 : m * m * m * (m * m) = m * m * m * m * m := by
    rw [← Int.mul_assoc (m * m * m) m m]
  have h2 : m * (m * m) = m * m * m := (Int.mul_assoc m m m).symm
  omega
