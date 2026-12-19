-- Prove2me | solution 1 for ReputationExit.ic_limit_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:21:58.563513+00:00
-- url     : https://prove2.me/submissions/956c78e1-ea9e-42ba-867d-c0cc11e6593a

import Mathlib.Tactic

set_option autoImplicit false

namespace ReputationExit

/-- **Incentive constraint in the small-variance limit** (proof of Theorem 2, pp. 36–37).
(1) If the survival probability under commitment is at least `1 - ε`, the zero-cost survival
probability is at most `ε`, and `ε (2 - κ) < 1 - κ`, then
`P(c*) - P(0) > κ (1 - P(0))`: the incentive constraint holds strictly.
(2) If instead the survival probability under commitment is at most `ε ≤ 1` and `ε < κ`, then
`(P(c*) - P(0)) / (1 - P(0)) < κ`: the incentive constraint fails. -/
theorem ic_limit_algebra_main {f f0 k ε : ℝ} :
    (k < 1 → 0 ≤ ε → ε * (2 - k) < 1 - k → 1 - ε ≤ f → f0 ≤ ε →
      k * (1 - f0) < f - f0) ∧
    (0 ≤ f0 → f0 < 1 → f ≤ ε → ε ≤ 1 → ε < k → (f - f0) / (1 - f0) < k) := by
  constructor
  · intro hk hε hsmall hf hf0
    have h1 : (1 - k) * f0 ≤ (1 - k) * ε := mul_le_mul_of_nonneg_left hf0 (by linarith)
    have e : f - f0 - k * (1 - f0) = f - k - (1 - k) * f0 := by ring
    have : 0 < f - f0 - k * (1 - f0) := by
      rw [e]; nlinarith
    linarith
  · intro hf0 hf01 hf hε1 hεk
    have hpos : 0 < 1 - f0 := by linarith
    rw [div_lt_iff₀ hpos]
    have h2 : ε * f0 ≤ f0 := mul_le_of_le_one_left hf0 hε1
    have h3 : ε * (1 - f0) < k * (1 - f0) := mul_lt_mul_of_pos_right hεk hpos
    nlinarith

end ReputationExit

theorem solution {f f0 k ε : ℝ} :
    (k < 1 → 0 ≤ ε → ε * (2 - k) < 1 - k → 1 - ε ≤ f → f0 ≤ ε →
      k * (1 - f0) < f - f0) ∧
    (0 ≤ f0 → f0 < 1 → f ≤ ε → ε ≤ 1 → ε < k → (f - f0) / (1 - f0) < k) :=
  ReputationExit.ic_limit_algebra_main
