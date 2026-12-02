-- Prove2me | solution 1 for WassInvCov.Shrinkage.rho_sq_gamma_sq_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:33:42.012955+00:00
-- url     : https://prove2.me/submissions/26ae2dbe-d277-4e45-817d-6532272711e1

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

open WassInvCov.Shrinkage
set_option linter.unusedVariables false

theorem solution {p : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (lam : Fin p → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (γs : ℝ) (hγs : 0 < γs) (hroot : phi16b ρ lam γs = 0) :
    ρ ^ 2 * γs ^ 2 = ∑ i, x16a lam γs i := by
  unfold phi16b at hroot
  have hscaled := congrArg (fun t : ℝ => γs * t) hroot
  simp only [mul_zero] at hscaled
  have hsum : (∑ i, x16a lam γs i) =
      γs * ((p : ℝ) - (1 / 2) *
        ((∑ i, Real.sqrt (lam i ^ 2 * γs ^ 2 + 4 * lam i * γs)) -
          (∑ i, lam i) * γs)) := by
    simp only [x16a, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul]
  rw [hsum]
  linear_combination hscaled

