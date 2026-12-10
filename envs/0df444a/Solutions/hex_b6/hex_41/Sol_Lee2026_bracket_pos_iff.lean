-- Prove2me | solution 1 for Lee2026.bracket_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:27:12.457352+00:00
-- url     : https://prove2.me/submissions/7d23041d-c235-4a6b-8fe5-90912cfaf54b

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution (δ θ a : ℝ) :
    0 < (1 + θ ^ 2) * a - (1 - θ ^ 2) * δ ↔ deltaEff δ θ < a := by
  rw [deltaEff, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith


