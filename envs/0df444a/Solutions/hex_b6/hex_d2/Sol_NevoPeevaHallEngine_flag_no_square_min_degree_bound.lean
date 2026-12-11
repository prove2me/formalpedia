-- Prove2me | solution 1 for NevoPeevaHallEngine.flag_no_square_min_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:58:37.073661+00:00
-- url     : https://prove2.me/submissions/b91af449-4ad4-4ba2-8f50-98957f285438

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Mathlib.Tactic.Linarith
open NevoPeevaHallEngine
theorem solution (d ℓ U : Nat)
    (hℓ5 : 5 ≤ ℓ) (hℓd : ℓ ≤ d)
    (hdc : 2 * U + (ℓ - 2) * (d - ℓ) + 3 * ℓ ≥ ℓ * d) :
    d ≤ U ∧ 2 * d + 1 ≤ 1 + d + U ∧ (6 ≤ d → 13 ≤ 1 + d + U) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ5
  have e1 : 5 + m + k - (5 + m) = k := by omega
  have e2 : 5 + m - 2 = 3 + m := by omega
  rw [e1, e2] at hdc
  have hU : 5 + m + k ≤ U := by nlinarith [Nat.zero_le (m*k), Nat.zero_le (m*m)]
  refine ⟨hU, by omega, fun h => by omega⟩
