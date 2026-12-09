-- Prove2me | solution 1 for Noba2021.Bridges.smoothedLowerCashCorrectionVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:36.270433+00:00
-- url     : https://prove2.me/submissions/db5a125d-ecd9-4f74-a1f1-68075cd9231f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β j : ℝ) (hj : 0≤j)
    (hAff : ∀ x ≤ 0,w x=w 0+β*x)
    (hG : ∀ x, Tendsto (fun ε => G ε x) (𝓝[>] (0:ℝ)) (𝓝 (w x)))
    (hDeriv : j=0 → Tendsto (fun ε => deriv (G ε) 0) (𝓝[>] (0:ℝ)) (𝓝 β)) :
    Tendsto (fun ε => (if j=0 then deriv (G ε) 0 else (G ε 0-G ε (-j))/j)-β)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  by_cases h : j=0
  · simpa only [if_pos h,sub_self] using (hDeriv h).sub_const β
  · have H := (((hG 0).sub (hG (-j))).div_const j).sub_const β
    have hJ : (w 0-w (-j))/j=β := by
      rw [hAff (-j) (neg_nonpos.mpr hj)]
      field_simp [h] <;> ring
    change Tendsto (fun ε => (G ε 0-G ε (-j))/j-β) (𝓝[>] (0:ℝ))
      (𝓝 ((w 0-w (-j))/j-β)) at H
    simpa only [if_neg h,hJ,sub_self] using H
