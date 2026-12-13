-- Prove2me | solution 1 for DiasRalphCVRepeater.success_probability_polynomial_scaling
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T04:45:24.899277+00:00
-- url     : https://prove2.me/submissions/273eddf3-160e-409f-bae8-c8dcbd5b0f50

import Mathlib
import Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel
open DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eq. (4) (p. 3): for every `P ∈ (0,1]` and every `k`, the repeater with
`M = 2^k` links succeeds with probability `P_M = P^{k+1}` and
`P_M = P^{log₂(2M)} = (2M)^{log₂ P}`; equivalently `P_M = (2M)^{−d}` with `d = log₂(1/P) ≥ 0`,
a polynomial decay in the number of links. -/
theorem solution (P : ℝ) (hP0 : 0 < P) (hP1 : P ≤ 1) (k : ℕ) :
    repeaterSuccess P k = P ^ Real.logb 2 (2 * (links k : ℝ)) ∧
    P ^ Real.logb 2 (2 * (links k : ℝ)) = (2 * (links k : ℝ)) ^ Real.logb 2 P ∧
    0 ≤ Real.logb 2 (1 / P) ∧
    repeaterSuccess P k = (2 * (links k : ℝ)) ^ (-Real.logb 2 (1 / P)) := by
  have hM : (links k : ℝ) = 2 ^ k := by simp [links]
  have h2M : 2 * (links k : ℝ) = 2 ^ (k + 1) := by rw [hM]; ring
  have hpos : 0 < 2 * (links k : ℝ) := by rw [h2M]; positivity
  have hlog : Real.logb 2 (2 * (links k : ℝ)) = (k + 1 : ℝ) := by
    rw [h2M, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have h1 : repeaterSuccess P k = P ^ Real.logb 2 (2 * (links k : ℝ)) := by
    rw [hlog, repeaterSuccess, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have h2 : P ^ Real.logb 2 (2 * (links k : ℝ)) = (2 * (links k : ℝ)) ^ Real.logb 2 P := by
    rw [Real.rpow_def_of_pos hP0, Real.rpow_def_of_pos hpos]
    congr 1
    unfold Real.logb
    ring
  have hinv : 1 ≤ 1 / P := one_le_one_div hP0 hP1
  have h3 : 0 ≤ Real.logb 2 (1 / P) := Real.logb_nonneg (by norm_num) hinv
  have hneg : -Real.logb 2 (1 / P) = Real.logb 2 P := by
    rw [one_div, Real.logb_inv]
    ring
  refine ⟨h1, h2, h3, ?_⟩
  rw [hneg, ← h2]
  exact h1
