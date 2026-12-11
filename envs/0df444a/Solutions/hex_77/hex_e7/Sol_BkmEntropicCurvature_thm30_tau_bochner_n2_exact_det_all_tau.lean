-- Prove2me | solution 1 for BkmEntropicCurvature.thm30_tau_bochner_n2_exact_det_all_tau
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:20:54.615553+00:00
-- url     : https://prove2.me/submissions/6de9cf62-7cd9-4d33-a966-7c1bb3549db0

import Mathlib

theorem solution (tau : Int) (htau : tau > 0) :
    let d := (1 + tau * tau) * (1 + tau * tau) * (1 + 4 * tau * tau)
           - 2 * (1 + tau * tau) * (1 + 4 * tau * tau)
           - (1 + tau * tau) * (1 + tau * tau)
           + 2 * ((1 - tau * tau) + 4 * tau * tau)
    (d = 4 * tau * tau * tau * tau * tau * tau) /\ (d > 0) := by
  intro d
  have h : d = 4 * tau * tau * tau * tau * tau * tau := by simp only [d]; ring
  refine ⟨h, ?_⟩
  rw [h]; positivity
