-- Prove2me | solution 1 for ProperEqExtensive.L41.floor_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:03:00.041345+00:00
-- url     : https://prove2.me/submissions/4f6048c0-7c1c-4593-a062-36fd911df9b0

import Mathlib

namespace ProperEqExtensive.L41

theorem floor_bound' (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 2 / 3) (k d : ℕ) (hk : k + 1 ≤ d) (x : ℝ)
    (hx : (min (ε / 2) (1 / 3)) ^ k / 2 ≤ x) :
    min (ε / 2) (1 / 3) = ε / 2 ∧ (ε / 2) ^ d ≤ x := by
  have hmin : min (ε / 2) (1 / 3) = ε / 2 := min_eq_left (by linarith)
  refine ⟨hmin, ?_⟩
  rw [hmin] at hx
  have hq0 : 0 ≤ ε / 2 := by positivity
  have hq1 : ε / 2 ≤ 1 / 2 := by linarith
  have hp : (ε / 2) ^ d ≤ (ε / 2) ^ (k + 1) := pow_le_pow_of_le_one hq0 (by linarith) hk
  have hk0 : 0 ≤ (ε / 2) ^ k := pow_nonneg hq0 _
  have e : (ε / 2) ^ (k + 1) = (ε / 2) ^ k * (ε / 2) := pow_succ _ _
  have e2 : (ε / 2) ^ k * (ε / 2) ≤ (ε / 2) ^ k * (1 / 2) := mul_le_mul_of_nonneg_left hq1 hk0
  linarith

end ProperEqExtensive.L41

theorem solution (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 2 / 3) (k d : ℕ) (hk : k + 1 ≤ d) (x : ℝ)
    (hx : (min (ε / 2) (1 / 3)) ^ k / 2 ≤ x) :
    min (ε / 2) (1 / 3) = ε / 2 ∧ (ε / 2) ^ d ≤ x :=
  ProperEqExtensive.L41.floor_bound' ε h0 h1 k d hk x hx
