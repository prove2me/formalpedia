-- Prove2me | solution 1 for MmsApsXos.theorem_D_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:37:06.028956+00:00
-- url     : https://prove2.me/submissions/4edcd6d0-1326-4fbb-a671-3010f1b06e60

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
open MmsApsXos Real
private lemma loglb : -(109/1000:ℝ) ≤ log (9/10) := by
  have h₁ := one_sub_inv_le_log_of_pos (by norm_num : 0<(19/20:ℝ))
  have h₂ := one_sub_inv_le_log_of_pos (by norm_num : 0<(18/19:ℝ))
  rw [show (9/10:ℝ) = (19/20)*(18/19) by norm_num, log_mul (by norm_num) (by norm_num)]
  norm_num at h₁ h₂
  linarith

theorem solution : ¬ (∀ (α : ℝ) (hα : 3 / 11 ≤ α) (hα' : α < 1 / 3) (ε : ℝ) (hε : 0 < ε)
    (ρs : ℝ) (hρs : α ≤ ρs) (hρs' : ρs < 1 - ε) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 - (α + ε)),
    ∃ C : ℝ, ∀ nstar n0 : ℕ, 1 ≤ nstar → 1 ≤ n0 →
      (n0 : ℝ) / nstar + ε * (5 / (4 * α) + (1 - Real.log (3 * α)) / (2 * (1 - 3 * α))) +
          2 * δ + C / Real.sqrt nstar ≤
        3 * (3 * α - ρs - α * Real.log (3 * α) + α * Real.log ρs) / (4 * α) +
          (1 - 3 * α + (12 * α - 3) * Real.log (3 * α)) / (2 * (1 - 3 * α)) →
      ρs + ε ≤ gammaF α nstar (1 - δ) ε n0) := by
  intro h
  obtain ⟨C,hC⟩ := h (3/10) (by norm_num) (by norm_num) (1/100000) (by norm_num)
    (999/1000) (by norm_num) (by norm_num) (1/1000) (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (10000*(|C|+1))
  have hk' : 10000 < (k:ℝ) := by linarith [abs_nonneg C]
  have hk0 : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  specialize hC (k^2) 1 (show 0 < k^2 by positivity) le_rfl
  rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg k)] at hC
  have hs : C/(k:ℝ) ≤ 1/10000 := (div_le_iff₀ (by positivity)).mpr (by linarith [le_abs_self C])
  have hs' : 1/(k:ℝ)^2 ≤ 1/10000 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ((k:ℝ)-100)])
  have hl := one_sub_inv_le_log_of_pos (by norm_num : 0<(999/1000:ℝ))
  norm_num at hl
  norm_num [gammaF] at hC
  rw [one_div] at hs'
  linarith [loglb]
