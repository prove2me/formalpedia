-- Prove2me | solution 1 for WassermanFaust.degreeCentralization_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:11:25.072248+00:00
-- url     : https://prove2.me/submissions/694eca47-fa88-4514-beef-0c2c9dddece9

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization
import Theorems.hex_44.hex_c8.Thm_WassermanFaust_sum_maxDegree_sub_degree_le

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem solution : degreeCentralization G ≤ 1 := by
  unfold degreeCentralization
  have := sum_maxDegree_sub_degree_le G
  rcases eq_or_ne ((Fintype.card V - 1 : ℕ) * (Fintype.card V - 2 : ℕ) : ℝ) 0 with h0 | h0
  · rw [h0, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    exact_mod_cast this
