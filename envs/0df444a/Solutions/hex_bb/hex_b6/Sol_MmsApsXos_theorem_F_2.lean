-- Prove2me | solution 1 for MmsApsXos.theorem_F_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:37:03.446065+00:00
-- url     : https://prove2.me/submissions/0b5220b2-f801-4722-9f14-81b4871ac54f

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
open MmsApsXos Real
private lemma loglb : -(109/1000:ℝ) ≤ log (9/10) := by
  have h₁ := one_sub_inv_le_log_of_pos (by norm_num : 0<(19/20:ℝ))
  have h₂ := one_sub_inv_le_log_of_pos (by norm_num : 0<(18/19:ℝ))
  rw [show (9/10:ℝ) = (19/20)*(18/19) by norm_num, log_mul (by norm_num) (by norm_num)]
  norm_num at h₁ h₂
  linarith

theorem solution : ¬ (∀ (α ε ρ β : ℝ) (hα : 3 / 11 ≤ α) (hα' : α < 1 / 3) (hε : 0 < ε)
    (hρ1 : α + ε ≤ ρ) (hρ2 : ρ < 1) (hβ3 : 3 * α + ε ≤ β) (n n0 d : ℕ)
    (hn0 : 1 ≤ n0) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h10 : (n0 : ℝ) / n + ε * (1 / α + (1 - Real.log (3 * α)) / (2 * (1 - 3 * α))) +
        (1 - β + (12 * α - 3) * Real.log β) / (2 * (1 - 3 * α)) + d * (1 - ρ / β) / n +
        3 * ((3 * α + ε) / β - ρ / β + 1 / (d : ℝ)) / (2 * (ρ / β) * (ρ * d / β + 1)) +
        3 * (1 - (3 * α + ε) / β) / (2 * ((3 * α + ε) / β) * ((3 * α + ε) * d / β + 1)) +
        3 * β * (β / d + 4 * α) / (4 * (3 * α + ε) * α * d) +
        (β - ε - 12 * α + 3) / (2 * d * (1 - 3 * α)) ≤
      3 * (3 * α - ρ - α * Real.log (3 * α) + α * Real.log ρ) / (4 * α) +
        (1 - 3 * α + (12 * α - 3) * Real.log (3 * α)) / (2 * (1 - 3 * α))),
    ρ ≤ gammaF α n β ε n0) := by
  intro h
  specialize h (3/10) (1/100000) (999/1000) (999/1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 100000 2 100000
    (by norm_num) (by norm_num) le_rfl
  have hlog := log_nonpos (by norm_num : 0≤(999/1000:ℝ)) (by norm_num)
  norm_num [gammaF] at h
  linarith [loglb]
