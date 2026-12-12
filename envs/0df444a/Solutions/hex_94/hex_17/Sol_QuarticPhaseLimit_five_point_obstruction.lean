-- Prove2me | solution 1 for QuarticPhaseLimit.five_point_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:37:01.309755+00:00
-- url     : https://prove2.me/submissions/43e38c53-2dbe-41c1-b720-c47d8e71d3cb

import Mathlib

set_option autoImplicit false

/-- A quartic phase cannot agree modulo integers with a cubic phase at five
equally spaced points when its fourth difference lies in the stated interval. -/
theorem solution
    (w A B C D x h ε : ℝ)
    (hlo : 16 * ε < 24 * w * h ^ 4)
    (hhi : 24 * w * h ^ 4 < 1 - 16 * ε) :
    ¬ ∀ j : Fin 5, ∃ k : ℤ,
      |w * (x + (j.val : ℝ) * h) ^ 4 -
        (A * (x + (j.val : ℝ) * h) ^ 3 + B * (x + (j.val : ℝ) * h) ^ 2 +
          C * (x + (j.val : ℝ) * h) + D) - k| ≤ ε := by
  intro hfit
  let f (j : Fin 5) : ℝ :=
    let t := x + (j.val : ℝ) * h
    w * t ^ 4 - (A * t ^ 3 + B * t ^ 2 + C * t + D)
  change ∀ j : Fin 5, ∃ k : ℤ, |f j - k| ≤ ε at hfit
  choose k hk using hfit
  let K := k 0 - 4 * k 1 + 6 * k 2 - 4 * k 3 + k 4
  have hdiff : f 0 - 4 * f 1 + 6 * f 2 - 4 * f 3 + f 4 = 24 * w * h ^ 4 := by
    norm_num [f]
    ring
  have hcast : (K : ℝ) = (k 0 : ℝ) - 4 * (k 1 : ℝ) + 6 * (k 2 : ℝ) -
      4 * (k 3 : ℝ) + (k 4 : ℝ) := by simp [K]
  have hbounds := fun j => abs_le.mp (hk j)
  have hdist : -16 * ε ≤ 24 * w * h ^ 4 - (K : ℝ) ∧
      24 * w * h ^ 4 - (K : ℝ) ≤ 16 * ε := by
    constructor <;>
      linarith only [hdiff, hcast, (hbounds 0).1, (hbounds 0).2, (hbounds 1).1,
        (hbounds 1).2, (hbounds 2).1, (hbounds 2).2, (hbounds 3).1,
        (hbounds 3).2, (hbounds 4).1, (hbounds 4).2]
  have hp : (0 : ℝ) < (K : ℝ) := by linarith [hdist.2]
  have hq : (K : ℝ) < 1 := by linarith [hdist.1]
  have hp' : 0 < K := by exact_mod_cast hp
  have hq' : K < 1 := by exact_mod_cast hq
  omega

