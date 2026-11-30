-- Prove2me | solution 1 for N4Code.universalBetter_of_equal_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:22.013384+00:00
-- url     : https://prove2.me/submissions/b3149b1f-67c2-4b5c-ab87-c6994e72a764

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C₁ C₂ C₃ : Code n)
    (h12 : UniversalEqual C₁ C₂) (h23 : UniversalBetter C₂ C₃) :
    UniversalBetter C₁ C₃ := by
  intro ε h0 h1
  have h12' := h12 ε h0 h1
  have h23' := h23 ε h0 h1
  linarith
end N4Code
