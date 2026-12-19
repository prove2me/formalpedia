-- Prove2me | solution 1 for Makespan3.history_lstar_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T12:35:22.344489+00:00
-- url     : https://prove2.me/submissions/3429abdc-8e21-4ca5-8040-e99593c2e946

import Definitions.hex_99.hex_97.Def_Makespan3
import Mathlib.Tactic.Linarith

theorem solution : ∀ v : ℝ, Makespan3.RootV v →
    194640/1000000 ≤ Makespan3.Lstar v ∧ Makespan3.Lstar v ≤ v^2 := by
  rintro v ⟨hl, hu, _⟩
  unfold Makespan3.Lstar
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]
  · nlinarith [sq_nonneg (v - 445 / 1000)]
