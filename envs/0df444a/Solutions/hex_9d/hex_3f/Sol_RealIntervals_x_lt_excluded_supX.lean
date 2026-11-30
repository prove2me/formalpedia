-- Prove2me | solution 1 for RealIntervals.x_lt_excluded_supX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:29.226838+00:00
-- url     : https://prove2.me/submissions/5864f58a-e438-4856-8f3e-71bc581a06e6

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {x supX : ℝ} (xX: x ∈ X)
    (h_supX: IsLUB X supX) (supX_X : supX ∉ X) : x < supX := by
  have : x ≠ supX := by
    intro x_eq_supX
    rw [← x_eq_supX] at supX_X
    contradiction
  exact Ne.lt_of_le this (h_supX.1 xX)
end RealIntervals
