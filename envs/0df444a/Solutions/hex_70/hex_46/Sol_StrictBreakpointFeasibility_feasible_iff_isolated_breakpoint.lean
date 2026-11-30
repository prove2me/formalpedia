-- Prove2me | solution 1 for StrictBreakpointFeasibility.feasible_iff_isolated_breakpoint
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T10:57:27.976146+00:00
-- url     : https://prove2.me/submissions/53397109-3a4d-447a-9714-6b0f2a823164

import Definitions.hex_b5.hex_b3.Def_T69StrictBreakpoint

open StrictBreakpointFeasibility

theorem solution (t : ℝ) :
    feasible t (1 / 2) 0 ↔ t = 1 / 2 := by
  unfold feasible strictExceedanceCount
  constructor
  · intro h
    simp [rates] at h
    linarith [h.1, h.2]
  · rintro rfl
    norm_num [rates]

