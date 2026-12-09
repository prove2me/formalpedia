-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_dist_triv_det_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:15:41.683155+00:00
-- url     : https://prove2.me/submissions/7c38db97-4d68-47c2-b0b4-c068934362e5

theorem solution (v k : Int) :
    (2 * (v - 1)) * (2 * (v - 1)) - (3 * v - 2 * k) * (3 * v - 2 * k) =
      (5 * v - 2 * k - 2) * (-v + 2 * k - 2) := by
  have hdiff : ∀ x y : Int, x * x - y * y = (x + y) * (x - y) := by
    intro x y
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
    omega
  have ha : 2 * (v - 1) + (3 * v - 2 * k) = 5 * v - 2 * k - 2 := by omega
  have hb : 2 * (v - 1) - (3 * v - 2 * k) = -v + 2 * k - 2 := by omega
  rw [hdiff (2 * (v - 1)) (3 * v - 2 * k), ha, hb]
