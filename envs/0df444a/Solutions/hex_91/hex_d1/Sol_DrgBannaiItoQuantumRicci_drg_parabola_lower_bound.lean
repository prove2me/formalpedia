-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.drg_parabola_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:01:49.193115+00:00
-- url     : https://prove2.me/submissions/e4f51697-5df6-41e1-9772-ccae5f2b30e5


theorem solution (k a1 c2 x : Int) :
    4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
      = (2 * x - a1) * (2 * x - a1) + (2 * k * c2 + a1 * c2 - 4 * k + 4 * c2 - a1 * a1) ∧
    (2 * x - a1) * (2 * x - a1) ≥ 0 := by
  refine ⟨by grind, ?_⟩
  rcases Int.le_total 0 (2 * x - a1) with h | h
  · exact Int.mul_nonneg h h
  · have h2 := Int.mul_nonneg (show 0 ≤ -(2 * x - a1) by omega) (show 0 ≤ -(2 * x - a1) by omega)
    have e : (-(2 * x - a1)) * (-(2 * x - a1)) = (2 * x - a1) * (2 * x - a1) := Int.neg_mul_neg _ _
    omega
