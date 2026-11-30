-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_11_combine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:53.250131+00:00
-- url     : https://prove2.me/submissions/53025a74-e1aa-4d26-bb32-61154d8f7a6e

import Mathlib

theorem solution (A tau W AH DU M wTstar lam nσ : ℝ) (hlam : 0 < lam)
    (h813 : W + (1 - 1 / lam) * AH - 2 * DU - nσ ≤ A)
    (h814 : tau ≤ AH / 2 + 3 * DU)
    (hAH : AH ≤ M) (hDU : DU ≤ M - wTstar + nσ) :
    W - 8 * DU - AH / lam - nσ ≤ A - 2 * tau ∧
    W - 8 * (M - wTstar) - M / lam - 9 * nσ ≤ A - 2 * tau := by
  have e : (1 - 1 / lam) * AH = AH - AH / lam := by ring
  have h1 : W - 8 * DU - AH / lam - nσ ≤ A - 2 * tau := by rw [e] at h813; linarith
  refine ⟨h1, ?_⟩
  have h2 : AH / lam ≤ M / lam := div_le_div_of_nonneg_right hAH hlam.le
  linarith
