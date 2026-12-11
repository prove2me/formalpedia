-- Prove2me | solution 1 for SpecialFunctionMonotonicity.digamma_upper_kernel_series_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:05:22.054926+00:00
-- url     : https://prove2.me/submissions/3e6ca69f-0a26-4b32-b098-58770b9c4691

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open SpecialFunctionMonotonicity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    4 * (2 * m) * (2 * m + 1) = 24 + 8 * (m - 1) * (2 * m + 3) ∧
    (2 ≤ m → 0 < 8 * (m - 1) * (2 * m + 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨by ring, fun h => ?_⟩
  have : 0 < k := by omega
  positivity
