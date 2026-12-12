-- Prove2me | solution 1 for QuantumMarginalMonogamy.dicke_half_filling_exact_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:06:55.262388+00:00
-- url     : https://prove2.me/submissions/21d00279-a8f4-4d5a-9470-c3c5d66f8e56

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution (m : Int) (hm : 2 ≤ m) :
    let n := 2 * m
    let u := m * (n - m)
    let r := m * (m - 1)
    r ^ 2 = u * (u - (n - 1)) ∧
    u + r = m * (n - 1) ∧
    (2 * u) = n * (u + r) / (n - 1) ∧
    (n - 1) ^ 2 - (n - 1) = (n - 1) * (n - 2) := by
  intro n u r
  simp only [n, u, r]
  have h : 2 * m * (m * (2 * m - 1)) = (2 * m * m) * (2 * m - 1) := by ring
  refine ⟨by ring, by ring, ?_, by ring⟩
  have : 2 * m * (m * (2 * m - m) + m * (m - 1)) = (2 * (m * (2 * m - m))) * (2 * m - 1) := by ring
  rw [this, Int.mul_ediv_cancel _ (by omega)]
