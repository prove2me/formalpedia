-- Prove2me | solution 1 for Lee2026.deltaEff_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:27:11.329852+00:00
-- url     : https://prove2.me/submissions/f4efcf55-a9ea-4d47-9ca4-a4b6bdd0979d

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution (δ : ℝ) : deltaEff δ 0 = δ ∧ deltaEff δ 1 = 0 := by
  constructor <;> simp [deltaEff]


