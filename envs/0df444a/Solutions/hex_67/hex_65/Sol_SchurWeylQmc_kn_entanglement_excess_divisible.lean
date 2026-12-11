-- Prove2me | solution 1 for SchurWeylQmc.kn_entanglement_excess_divisible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:07:36.555334+00:00
-- url     : https://prove2.me/submissions/1bd7c564-5518-4c11-a7c0-0fd7c9650e93

import Mathlib.Tactic

theorem solution (q d : Int) :
    let n := q * d
    let qmc4 := n * (n - 1) - q * d * (q - d)
    let prod4 := q * q * d * (d - 1)
    qmc4 - prod4 = n * (d - 1) := by
  intro n qmc4 prod4
  simp only [n, qmc4, prod4]
  ring
