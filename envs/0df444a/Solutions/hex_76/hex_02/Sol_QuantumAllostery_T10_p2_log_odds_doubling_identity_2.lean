-- Prove2me | solution 2 for QuantumAllostery.T10_p2_log_odds_doubling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:15:33.45392+00:00
-- url     : https://prove2.me/submissions/319aa249-dc31-473b-8877-60cdd0dc3859

theorem solution (c c0 c1 : Int) :
    2 * ((c + c0) * (c + c1)) - c * (2 * c + c0 + c1) =
    c * (c0 + c1) + 2 * (c0 * c1) := by
  simp only [Int.add_mul, Int.mul_add]
  have h1 : c0 * c = c * c0 := by ac_rfl
  have h2 : c * (2 * c) = 2 * (c * c) := by ac_rfl
  rw [h1, h2]
  omega
