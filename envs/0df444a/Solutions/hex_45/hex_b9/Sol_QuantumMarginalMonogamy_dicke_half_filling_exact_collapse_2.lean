-- Prove2me | solution 2 for QuantumMarginalMonogamy.dicke_half_filling_exact_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:07:12.323789+00:00
-- url     : https://prove2.me/submissions/d86bce1b-4340-4b89-8a65-880b374780f2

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
  have h1 : r ^ 2 = u * (u - (n - 1)) := by grind
  have h2 : u + r = m * (n - 1) := by grind
  have h3 : 2 * u = n * (u + r) / (n - 1) := by
    have hnum : n * (u + r) = (2 * u) * (n - 1) := by grind
    rw [hnum, Int.mul_ediv_cancel _ (by omega)]
  have h4 : (n - 1) ^ 2 - (n - 1) = (n - 1) * (n - 2) := by grind
  exact ⟨h1, h2, h3, h4⟩
