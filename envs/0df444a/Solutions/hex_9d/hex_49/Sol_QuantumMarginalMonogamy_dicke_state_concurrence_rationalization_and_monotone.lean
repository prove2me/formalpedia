-- Prove2me | solution 1 for QuantumMarginalMonogamy.dicke_state_concurrence_rationalization_and_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:06:55.653356+00:00
-- url     : https://prove2.me/submissions/1bf59946-8865-4593-91fb-c57f5e52fc13

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (n k r : Int) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hr_nonneg : 0 ≤ r) (hr_sq : r ^ 2 = k * (n - k) * (k * (n - k) - (n - 1))) :
    let u := k * (n - k)
    u - (n - 1) = (k - 1) * (n - 1 - k) ∧
    n - 1 ≤ u ∧
    0 < u + r ∧
    (u - r) * (u + r) = u * (n - 1) ∧
    (k = 1 ∨ k = n - 1 ↔ u = n - 1) := by
  intro u
  have hfac : u - (n - 1) = (k - 1) * (n - 1 - k) := by grind
  have hge : n - 1 ≤ u := by
    have hm : 0 ≤ (k - 1) * (n - 1 - k) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hpos : 0 < u + r := by omega
  have hrat : (u - r) * (u + r) = u * (n - 1) := by grind
  have hiff : k = 1 ∨ k = n - 1 ↔ u = n - 1 := by
    constructor
    · intro h; rcases h with rfl | rfl <;> grind
    · intro heq
      have hzero : (k - 1) * (n - 1 - k) = 0 := by omega
      have hdisj := Int.mul_eq_zero.mp hzero
      omega
  exact ⟨hfac, hge, hpos, hrat, hiff⟩
