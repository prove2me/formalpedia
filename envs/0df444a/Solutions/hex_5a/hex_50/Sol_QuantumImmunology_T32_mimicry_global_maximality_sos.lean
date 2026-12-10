-- Prove2me | solution 1 for QuantumImmunology.T32_mimicry_global_maximality_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:25:01.279532+00:00
-- url     : https://prove2.me/submissions/2a35879e-feee-49de-9e0d-6e9f0d3fdbcb

import Mathlib.Tactic

theorem solution (r x S : Int) :
    let num := S * (S + r) - 2 * (r * x)
    let del2 := (S - r) * (S - r) + 4 * (r * (S - x))
    let diff := 2 * (r * x) - r * (S + r)
    num * num - (S * S - r * r) * del2 = diff * diff := by
  intro num del2 diff
  simp only [num, del2, diff]
  ring
