-- Prove2me | solution 1 for Yao2026CycleCounts.lt_two_thirds_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:17:57.071717+00:00
-- url     : https://prove2.me/submissions/03713d42-aa54-4929-a4fa-7ac6b96b91b1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib
open Yao2026CycleCounts

open Finset Filter Topology

theorem solution (α : ℝ) : α < 2 / 3 ↔ ∀ k : ℕ, 3 ≤ k → α < alphaK k := by
  unfold alphaK
  constructor
  · intro h k hk
    have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
    have : 1 / (k:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
    linarith
  · intro h
    have := h 3 le_rfl
    norm_num at this; linarith


