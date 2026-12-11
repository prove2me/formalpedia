-- Prove2me | solution 2 for SpecialFunctionMonotonicity.fact_pos_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:57.351541+00:00
-- url     : https://prove2.me/submissions/71295c7a-9419-4ef7-827e-c4323baeacaf

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution : ∀ m : Nat, 1 ≤ m → fact m = m * fact (m - 1) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [fact]
