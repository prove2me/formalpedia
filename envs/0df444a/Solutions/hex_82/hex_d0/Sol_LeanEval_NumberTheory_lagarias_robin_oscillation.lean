-- Prove2me | solution 1 for LeanEval.NumberTheory.lagarias_robin_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:25.626599+00:00
-- url     : https://prove2.me/submissions/817a0a6e-39e2-4dbe-9732-2c38c9506976

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
open scoped ArithmeticFunction.sigma
theorem solution (hRH : ¬ RiemannHypothesis) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
            C * (n : ℝ) * Real.log (Real.log (n : ℝ)) /
              Real.rpow (Real.log (n : ℝ)) β ≤
          ((σ 1 n : ℕ) : ℝ) := absurd mathlib_riemannHypothesis hRH
