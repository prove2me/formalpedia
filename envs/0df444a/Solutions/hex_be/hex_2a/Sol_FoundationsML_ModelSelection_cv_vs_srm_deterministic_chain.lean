-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_vs_srm_deterministic_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:56.20437+00:00
-- url     : https://prove2.me/submissions/f512179e-82b7-4368-a2c8-50e37e5167ca

import Mathlib

theorem solution (R V : ℕ → ℝ) (α ε : ℝ) (m kCV kSRM : ℕ) (hα : 0 < α) (hm : 0 < m)
    (hkCV : 1 ≤ kCV) (hkSRM : 1 ≤ kSRM)
    (hmin : V kCV ≤ V kSRM)
    (hdevCV : R kCV - V kCV ≤ ε + Real.sqrt (Real.log kCV / (α * m)))
    (hdevSRM : V kSRM - R kSRM ≤ ε + Real.sqrt (Real.log kSRM / (α * m))) :
    R kCV - R kSRM ≤
      2 * Real.sqrt (Real.log (max kCV kSRM : ℕ) / (α * m)) + 2 * ε := by
  have hden : 0 < α * m := mul_pos hα (by exact_mod_cast hm)
  have mono : ∀ k : ℕ, 1 ≤ k → k ≤ max kCV kSRM →
      Real.sqrt (Real.log k / (α * m)) ≤
        Real.sqrt (Real.log (max kCV kSRM : ℕ) / (α * m)) := by
    intro k hk hkm
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hden.le)
    exact Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hkm)
  have a := mono kCV hkCV (le_max_left _ _)
  have b := mono kSRM hkSRM (le_max_right _ _)
  linarith
