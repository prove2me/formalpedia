-- Prove2me | solution 1 for WassInvCov.Shrinkage.eq_17
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:33:41.876627+00:00
-- url     : https://prove2.me/submissions/21f36bff-01d9-4577-a9bd-f00e9638c46d

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

open MeasureTheory ProbabilityTheory Matrix

open WassInvCov.Shrinkage
set_option linter.unusedVariables false

theorem solution {p : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (lam : Fin p → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (γs : ℝ) (hγs : 0 < γs) (hroot : phi16b ρ lam γs = 0) :
    ∀ i, γs ^ 2 * x16a lam γs i * lam i = (γs - x16a lam γs i) ^ 2 := by
  intro i
  let u : ℝ := lam i * γs
  have hu : 0 ≤ u := mul_nonneg (hlam i) hγs.le
  let s := Real.sqrt (u ^ 2 + 4 * u)
  have hs : s ^ 2 = u ^ 2 + 4 * u :=
    Real.sq_sqrt (by positivity)
  have hquad : u * (1 - (s - u) / 2) = ((s - u) / 2) ^ 2 := by
    linear_combination (- (1 / 4 : ℝ)) * hs
  have hx : x16a lam γs i = γs * (1 - (s - u) / 2) := by
    unfold x16a
    have hrad : lam i ^ 2 * γs ^ 2 + 4 * lam i * γs = u ^ 2 + 4 * u := by
      dsimp [u]
      ring
    rw [hrad]
    change γs * (1 - 1 / 2 * (s - u)) = _
    ring
  rw [hx]
  calc
    _ = γs ^ 2 * (u * (1 - (s - u) / 2)) := by dsimp [u]; ring
    _ = γs ^ 2 * ((s - u) / 2) ^ 2 := by rw [hquad]
    _ = _ := by ring

