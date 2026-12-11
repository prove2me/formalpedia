-- Prove2me | solution 1 for QuantumGeneRegulation.T03_classical_koff_monotone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:01:37.213062+00:00
-- url     : https://prove2.me/submissions/782e6dea-84d1-4692-aa12-705781444249

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution (a b g : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    (a + 1) * (a + 1 + g) ≤ (a + b + 1) * (a + b + 1 + g) := by nlinarith [mul_nonneg ha hb, mul_nonneg hb hg, mul_nonneg hb hb, mul_nonneg ha hg]
