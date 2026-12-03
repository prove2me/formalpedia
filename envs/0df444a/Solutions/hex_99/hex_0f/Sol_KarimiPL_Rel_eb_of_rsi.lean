-- Prove2me | solution 1 for KarimiPL.Rel.eb_of_rsi
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:07.387466+00:00
-- url     : https://prove2.me/submissions/3c691958-ab66-4077-bfc1-e3d82fca9314

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (p : E d → E d) (hp : IsProjSel f p)
    (μ : ℝ) (hμ : 0 < μ) (hRSI : RSI f p μ) :
    EB f p μ := by
  intro x
  by_cases hz : ‖p x - x‖ = 0
  · simpa only [hz, mul_zero] using norm_nonneg (gradient f x)
  · have hpos : 0 < ‖p x - x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      (μ * ‖p x - x‖) * ‖p x - x‖ = μ * ‖p x - x‖ ^ 2 := by ring
      _ ≤ inner ℝ (gradient f x) (x - p x) := hRSI x
      _ ≤ ‖gradient f x‖ * ‖x - p x‖ := real_inner_le_norm _ _
      _ = ‖gradient f x‖ * ‖p x - x‖ := by rw [norm_sub_rev x (p x)]
