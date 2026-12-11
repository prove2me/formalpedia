-- Prove2me | solution 1 for QuantumAllostery.T34_goldilocks_dephasing_balance_positive
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:15:43.133354+00:00
-- url     : https://prove2.me/submissions/763ed033-f76b-4c7c-8e5c-30dc4f2add62


theorem solution (K Om : Int) (hK : 2 ≤ K) (hOm : 0 < Om) :
    0 < 2 * (K - 1) * (Om * Om) := by
  exact Int.mul_pos (by omega) (Int.mul_pos hOm hOm)
