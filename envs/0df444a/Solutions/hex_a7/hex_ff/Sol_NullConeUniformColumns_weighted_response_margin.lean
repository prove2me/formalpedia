-- Prove2me | solution 1 for NullConeUniformColumns.weighted_response_margin
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:20:51.296052+00:00
-- url     : https://prove2.me/submissions/9eb59a69-0f9f-48a0-859b-b74cedc9c9bf

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith



namespace NullConeUniformColumns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem checked_weighted_response_margin (yIn yOut dIn dOut : H)
    (orthIn : inner ℂ yIn dOut = 0) (orthOut : inner ℂ yOut dIn = 0)
    (hyIn : ‖yIn‖ ≤ 1) {signal error xBound yBound : ℝ}
    (hSignal : signal ≤ |(inner ℂ (yIn + yOut) (dIn + dOut)).im| + error)
    (hRejected : |(inner ℂ yOut dOut).im| ≤ xBound * yBound) :
    max 0 (signal - error - xBound * yBound) ≤ ‖dIn‖ := by
  have split : inner ℂ (yIn + yOut) (dIn + dOut) =
      inner ℂ yIn dIn + inner ℂ yOut dOut := by
    simp [inner_add_left, inner_add_right, orthIn, orthOut]
  have admitted : |(inner ℂ yIn dIn).im| ≤ ‖dIn‖ := by
    have size : ‖yIn‖ * ‖dIn‖ ≤ ‖dIn‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hyIn (norm_nonneg dIn)
    exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans size)
  have whole : |(inner ℂ (yIn + yOut) (dIn + dOut)).im| ≤ ‖dIn‖ + xBound * yBound := by
    rw [split, Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add admitted hRejected)
  rw [max_le_iff]
  exact ⟨norm_nonneg _, by linarith [whole, hSignal]⟩

end NullConeUniformColumns


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]  (yIn yOut dIn dOut : H)
    (orthIn : inner ℂ yIn dOut = 0) (orthOut : inner ℂ yOut dIn = 0)
    (hyIn : ‖yIn‖ ≤ 1) {signal error xBound yBound : ℝ}
    (hSignal : signal ≤ |(inner ℂ (yIn + yOut) (dIn + dOut)).im| + error)
    (hRejected : |(inner ℂ yOut dOut).im| ≤ xBound * yBound) :
    max 0 (signal - error - xBound * yBound) ≤ ‖dIn‖ := by
  exact NullConeUniformColumns.checked_weighted_response_margin yIn yOut dIn dOut orthIn orthOut hyIn hSignal hRejected
