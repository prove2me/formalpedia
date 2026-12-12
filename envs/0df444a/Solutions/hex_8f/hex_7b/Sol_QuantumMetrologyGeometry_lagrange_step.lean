-- Prove2me | solution 1 for QuantumMetrologyGeometry.lagrange_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:13.648255+00:00
-- url     : https://prove2.me/submissions/bd6076ca-3b86-4c04-8223-26c5a82ad267

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (a b : Int) : ∀ l : List (Int × Int),
    a * a * sumSqSnd l + b * b * sumSqFst l - 2 * a * b * sumDot l = sumCrossSq a b l := by
  intro l; induction l with
  | nil => simp [sumSqSnd, sumSqFst, sumDot, sumCrossSq]
  | cons h t ih => obtain ⟨c, d⟩ := h; simp only [sumSqSnd, sumSqFst, sumDot, sumCrossSq]; rw [← ih]; ring
