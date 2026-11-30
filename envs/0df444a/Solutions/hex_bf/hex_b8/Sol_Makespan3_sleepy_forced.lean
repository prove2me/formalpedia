-- Prove2me | solution 1 for Makespan3.sleepy_forced
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T18:15:02.164464+00:00
-- url     : https://prove2.me/submissions/fa24c929-a230-4807-bd42-826927025cfd

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_12.hex_4f.Thm_Makespan3_sleepy_two
import Theorems.hex_f5.hex_81.Thm_Makespan3_sleepy_three
import Theorems.hex_c9.hex_36.Thm_Makespan3_sleepy_six
import Theorems.hex_2f.hex_a3.Thm_Makespan3_sleepy_eight
import Theorems.hex_0e.hex_c2.Thm_Makespan3_adaptive_phi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Makespan3

namespace Makespan3.SleepyForcedProof

theorem w_bounds {w : ℝ} (hw : RootW w) : 8037/10000 < w ∧ w < 8038/10000 := by
  unfold RootW at hw
  constructor
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8037/10000), sq_nonneg w]
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8038/10000), sq_nonneg w]

theorem forced_mono {r : LockRule} {q q' : ℝ} (h : ForcedLower r q) (hq : q' ≤ q) :
    ForcedLower r q' := fun ρ hρ => h ρ (lt_of_lt_of_le hρ hq)

end Makespan3.SleepyForcedProof

open Makespan3.SleepyForcedProof in
theorem solution (w : ℝ) (hw : RootW w) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ForcedLower (sleepy α) (1 + w/(1+w)) := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have h1w : 0 < 1 + w := by linarith
  have hH : w/(1+w) < 44562/100000 := by
    rw [div_lt_iff₀ h1w]; linarith
  rcases le_or_gt α (1 - w) with ha | ha
  · -- two jobs
    refine forced_mono (Makespan3.sleepy_two α h0 (by linarith)) ?_
    have h2a : 0 < 2 - α := by linarith
    have : w/(1+w) ≤ (1 - α)/(2 - α) := by
      rw [div_le_div_iff₀ h1w h2a]; nlinarith
    linarith
  rcases le_or_gt α (201/1000) with hb | hb
  · -- eight jobs
    exact forced_mono (Makespan3.sleepy_eight w hw α ha.le hb)
      (Makespan3.adaptive_phi w hw α ha.le hb)
  rcases le_or_gt α (9/40) with hc | hc
  · -- six jobs
    refine forced_mono (Makespan3.sleepy_six α (by linarith) (by linarith)) ?_
    linarith
  · -- three equal jobs
    refine forced_mono (Makespan3.sleepy_three α h0 h1) ?_
    linarith
